#!/usr/bin/env python3
"""Recover exact recorded HOL core source bytes; never compile or execute HOL."""
import argparse
import datetime
import hashlib
import json
from pathlib import Path
import re
import tarfile

ARCHIVE_SHA256 = "31414bb6b50fdadb6d56fd011d1bdc9b8eeca360e16885c10e44edee7b98de72"
PROVENANCE_SHA256 = "53da4ab27fdb6d451c66401ff215d6f46174e6438eb62f6b22444bee73ae9b69"
ARCHIVE_ROOT = "hol-light-3.1.0+git20260619"
VIRTUAL_ROOT = Path("/usr/share/hol-light")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def recover(archive, destination, receipt):
    repo = Path(__file__).resolve().parents[2]
    provenance_path = repo / "verification/logs/hol-native-core-source-provenance-v1.json"
    if sha(provenance_path.read_bytes()) != PROVENANCE_SHA256:
        raise ValueError("historical provenance file hash mismatch")
    provenance = json.loads(provenance_path.read_text())
    archive_hash = sha(archive.read_bytes())
    if archive_hash != ARCHIVE_SHA256:
        raise ValueError("archive SHA256 mismatch")
    if destination.exists() or receipt.exists():
        raise FileExistsError("use fresh output paths; existing evidence is preserved")
    recipe_path = repo / "hol-light/verify.sh"
    recipe = recipe_path.read_text()
    match = re.search(r"cat << 'EOF' > hol_fast_src.ml\n(.*?)\nEOF", recipe, re.S)
    if not match:
        raise ValueError("generated core source recipe absent")
    sources = {"hol_fast_src.ml": (match.group(1) + "\n").encode()}
    with tarfile.open(archive) as tar:
        for historical, expected in provenance["sources"].items():
            name = Path(historical).name
            if name not in sources:
                member = tar.getmember(ARCHIVE_ROOT + "/" + name)
                if not member.isfile():
                    raise ValueError("nonregular source member: " + name)
                sources[name] = tar.extractfile(member).read()
            if sha(sources[name]) != expected["sha256"]:
                raise ValueError("historical source SHA256 mismatch: " + name)

    # This implements the historical source-only provenance recipe, preserving
    # its virtual filenames so the generated text has the historical exact hash.
    output = []
    loaded = set()

    def inline(name):
        data = sources[name]
        virtual = VIRTUAL_ROOT / name
        output.extend([f"(* {virtual} *)\n", f'#1 "{virtual}"\n'])
        for idx, line in enumerate(data.decode().splitlines()):
            directive = re.match(r'^\s*(loadt|loads|needs)\s*"([^"]+)"\s*;;(.*)$', line)
            if directive:
                fn, target, tail = directive.groups()
                if fn == "loads" and target == "update_database.ml":
                    continue
                target = target.removeprefix("$/")
                if Path(target).name != target or target not in sources:
                    raise ValueError("unexpected source load: " + target)
                fid = (target, hashlib.md5(sources[target]).digest())
                if fn != "needs" or fid not in loaded:
                    inline(target)
                output.extend([f'#{idx + 1} "{virtual}"\n', tail + "\n", f'#{idx + 2} "{virtual}"\n'])
            else:
                output.append(line + "\n")
        digest = hashlib.md5(data).digest()
        numbers = "; ".join(str(x) for x in digest)
        output.extend(["(* update digest *)\n", "loaded_files := \n",
                       f"  let digest_bytes = [|{numbers}|] in\n",
                       "  let digest = Bytes.init (Array.length digest_bytes) (fun i -> Char.chr digest_bytes.(i)) in\n",
                       f'  ("{name}", Bytes.to_string digest)::!loaded_files;;\n\n'])
        loaded.add((name, digest))

    inline("hol_fast_src.ml")
    inlined = "".join(output).encode()
    if sha(inlined) != provenance["inlined_source_sha256"]:
        raise ValueError("historical inlined source SHA256 mismatch")
    destination.mkdir(parents=True)
    for name, data in sources.items():
        (destination / name).write_bytes(data)
    (destination / "hol_fast_inlined.ml").write_bytes(inlined)
    report = {
        "recorded_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "status": "exact_recorded_core_sources_recovered_no_compile_or_proof",
        "archive": str(archive.resolve()), "archive_sha256": archive_hash,
        "archive_url": "https://deb.debian.org/debian/pool/main/h/hol-light/hol-light_3.1.0+git20260619.orig.tar.xz",
        "archive_authentication": "TLS download; SHA256 matches HTTPS Debian .dsc. The .dsc OpenPGP signature was not checked. Every recovered core source and generated inline text separately matches the historical repository SHA256 pins.",
        "historical_provenance": str(provenance_path.relative_to(repo)),
        "historical_provenance_sha256": sha(provenance_path.read_bytes()),
        "recipe": str(recipe_path.relative_to(repo)), "recipe_sha256": sha(recipe_path.read_bytes()),
        "source_count": len(sources),
        "sources": {str(VIRTUAL_ROOT / name): {"local": str((destination / name).resolve()), "sha256": sha(data)} for name, data in sources.items()},
        "inlined_source_sha256": sha(inlined),
        "compiler_executed": False, "HOL_executed": False, "full_port_complete": False,
    }
    with receipt.open("x") as handle:
        json.dump(report, handle, indent=2)
        handle.write("\n")
    print(json.dumps({"status": report["status"], "sources": len(sources), "receipt": str(receipt)}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--destination", type=Path, required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    args = parser.parse_args()
    recover(args.archive, args.destination, args.receipt)
