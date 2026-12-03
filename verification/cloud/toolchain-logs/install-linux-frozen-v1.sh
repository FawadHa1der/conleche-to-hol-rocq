#!/usr/bin/env bash
# Rebuild the pinned Linux tools. This does not replay or accept project proofs.
set -euo pipefail
repo_root=/workspace/conleche-to-hol-rocq
proof_root=${PROOF_NATIVE_ROOT:-"$(dirname -- "$repo_root")/.proof-native"}
mkdir -p "$proof_root/cloud-bootstrap" "$(dirname -- "$repo_root")/.proof-linux"
exec 9>"$(dirname -- "$repo_root")/.proof-linux/proof.lock"
flock -n 9 || { echo 'Another compiler/kernel/HOL job owns the proof lock.' >&2; exit 75; }
run_dir=$(mktemp -d "$proof_root/cloud-bootstrap/install-$(date -u +%Y%m%dT%H%M%SZ)-XXXXXX")
exec > >(tee "$run_dir/install.log") 2>&1
trap 'rc=$?; printf "%s\n" "$rc" > "$run_dir/exit-status"; exit "$rc"' EXIT
printf 'Repository: %s\nTool root: %s\n' "$repo_root" "$proof_root"
for executable in git curl python3 gcc make ar patch pkg-config dpkg-deb; do command -v "$executable"; done
pkg-config --exists gmp
test -f /usr/include/pcre2.h
# m4 is a build prerequisite; install the verified Debian archive without root.
# Its SHA256 was checked against Debian's signature-verified trixie index.
m4_archive="$proof_root/cloud-bootstrap/m4_1.4.19-8_amd64.deb"
if [[ ! -f "$m4_archive" ]]; then
  curl --fail --location --retry 3 https://deb.debian.org/debian/pool/main/m/m4/m4_1.4.19-8_amd64.deb -o "$m4_archive"
fi
printf '%s  %s\n' 221b3e224708c1da2a1a88b6824380593579b2254ae7d914afa14cbd5d343334 "$m4_archive" | sha256sum --check
if [[ ! -e "$proof_root/system-tools/usr/bin/m4" ]]; then
  mkdir -p "$proof_root/system-tools"
  dpkg-deb -x "$m4_archive" "$proof_root/system-tools"
fi
printf '%s  %s\n' 24066e3ebc4b7a0eeb33b3d50e108afcfd384f1f01dd1797fa0423d5494cce16 "$proof_root/system-tools/usr/bin/m4" | sha256sum --check
export PATH="$proof_root/system-tools/usr/bin:$PATH"
export XDG_CACHE_HOME="$proof_root/cache"
mkdir -p "$XDG_CACHE_HOME"
m4 --version
opam_bin="$proof_root/cloud-bootstrap/opam"
opam_digest=b533d393a6967150d6ef41cb3d71e147e93ecbabeb59e921aa412c0ae79ebe3d
if [[ ! -f "$opam_bin" ]]; then
  curl --fail --location --retry 3 https://github.com/ocaml/opam/releases/download/2.6.1/opam-2.6.1-x86_64-linux -o "$opam_bin"
fi
printf '%s  %s\n' "$opam_digest" "$opam_bin" | sha256sum --check
chmod +x "$opam_bin"
test "$("$opam_bin" --version)" = 2.6.1
opam_repo="$proof_root/opam-repository"
opam_revision=775b013138607193262e620c010278492809e35f
if [[ ! -e "$opam_repo" ]]; then
  git init "$opam_repo"
  git -C "$opam_repo" remote add origin https://github.com/ocaml/opam-repository.git
  git -C "$opam_repo" fetch --depth 1 origin "$opam_revision"
  git -C "$opam_repo" checkout --detach "$opam_revision"
fi
test "$(git -C "$opam_repo" rev-parse HEAD)" = "$opam_revision"
test -z "$(git -C "$opam_repo" status --porcelain)"
export OPAMROOT="$proof_root/opam" OPAMJOBS=1 OPAMDOWNLOADJOBS=1 OPAMKEEPLOGS=1
if [[ ! -f "$OPAMROOT/config" ]]; then
  # The Cloud task's outer sandbox remains active; nested opam bwrap is unused.
  "$opam_bin" init --bare --no-setup --disable-sandboxing --yes default "$opam_repo"
fi
if ! "$opam_bin" switch list --short | rg -x -q conleche-linux; then
  "$opam_bin" switch create conleche-linux ocaml-base-compiler.5.4.1 --jobs=1 --yes
fi
"$opam_bin" install --switch=conleche-linux --yes --jobs=1 ocaml-base-compiler.5.4.1
opam_activation=$("$opam_bin" env --switch=conleche-linux --set-switch)
eval "$opam_activation"
test "$(ocamlc -version)" = 5.4.1
"$opam_bin" install --yes --jobs=1 rocq-runtime.9.2.0 rocq-core.9.2.0 rocq-stdlib.9.2.0 zarith.1.14
python3 - --proof-root "$proof_root" <<'CLOUD_MIRROR_PY'
#!/usr/bin/env python3
"""Cache byte-identical Debian mirrors of pinned opam dependency archives.

This changes no opam metadata or checksums. Every advertised SHA256/SHA512
checksum in the pinned package's url block must match before cache insertion.
"""
import argparse
import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof-root', required=True, type=Path)
    args = parser.parse_args()
    root = args.proof_root.resolve()
    packages = root / 'opam-repository/packages'
    cache = root / 'opam/download-cache'
    run = Path(tempfile.mkdtemp(prefix='dependency-mirrors-', dir=root / 'cloud-bootstrap'))
    records = []
    try:
        for name, version in (
            ('fmt', '0.11.0'), ('bos', '0.2.1'), ('astring', '0.8.5'),
            ('rresult', '0.7.0'), ('logs', '0.10.0'), ('topkg', '1.1.1'),
        ):
            metadata = packages / name / f'{name}.{version}' / 'opam'
            source = metadata.read_text()
            block = source[source.index('url {'):]
            hashes = re.findall(r'"(sha256|sha512)=([0-9a-f]+)"', block)
            assert hashes, f'No trusted checksums in {metadata}'
            paths = [cache / alg / digest[:2] / digest for alg, digest in hashes]
            if all(p.is_file() and hashlib.new(alg, p.read_bytes()).hexdigest() == digest
                   for p, (alg, digest) in zip(paths, hashes)):
                records.append({'package': f'{name}.{version}', 'state': 'verified_existing_cache',
                                'checksums': dict(hashes)})
                continue
            url = (f'https://deb.debian.org/debian/pool/main/o/ocaml-{name}/'
                   f'ocaml-{name}_{version}.orig.tar.bz2')
            downloaded = run / f'{name}-{version}.tar.bz2'
            subprocess.run(['curl', '--fail', '--location', '--retry', '3',
                            url, '-o', str(downloaded)], check=True)
            data = downloaded.read_bytes()
            for alg, digest in hashes:
                assert hashlib.new(alg, data).hexdigest() == digest, f'Mirror mismatch: {url}'
            for path in paths:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
            records.append({'package': f'{name}.{version}', 'state': 'verified_and_cached',
                            'mirror': url, 'checksums': dict(hashes),
                            'metadata_sha256': hashlib.sha256(metadata.read_bytes()).hexdigest()})
    finally:
        (run / 'receipt.json').write_text(json.dumps({
            'created_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
            'scope': 'dependency archive verification only; no project proof acceptance',
            'records': records,
        }, indent=2) + '\n')
        print(run / 'receipt.json')


if __name__ == '__main__':
    main()

CLOUD_MIRROR_PY
# not-ocamlfind lists xdot for its optional `package-graph -xdot` GUI.
# The inspected 0.15 source defaults that flag to false. No proof/build invokes
# that feature; actual conf-* package checks remain enabled, including m4.
"$opam_bin" install --no-depexts --yes --jobs=1 camlp5.8.05.03 camlp-streams.5.0.1
"$opam_bin" list --installed --columns=name,version > "$run_dir/installed-packages.txt"
python3 - "$run_dir/installed-packages.txt" <<'PY'
import sys
actual = dict(line.split() for line in open(sys.argv[1]) if line.strip() and not line.startswith('#'))
for name, version in {
    'ocaml': '5.4.1', 'rocq-runtime': '9.2.0', 'rocq-core': '9.2.0',
    'rocq-stdlib': '9.2.0', 'camlp5': '8.05.03', 'zarith': '1.14',
    'camlp-streams': '5.0.1',
}.items():
    assert actual.get(name) == version, (name, actual.get(name), version)
PY
"$opam_bin" switch export "$run_dir/switch.export"
ocamlc -version
coqc --version
coqchk --version
camlp5r -v
python3 - "$OPAMROOT" <<'PY'
import hashlib, pathlib, sys
root = pathlib.Path(sys.argv[1])
for digest in (
    'd4528517aaa1a44b8e2b1bc109a1ed0a5e0014f3ddc4feb8906b11a7e063e89a',
    'a45280ab4fbaac7540b136a6b073b4a6db15739ec1e149bded43fa6f4fc25f20',
):
    artifact = root / 'download-cache/sha256' / digest[:2] / digest
    assert artifact.is_file(), f'Missing pinned archive: {artifact}'
    assert hashlib.sha256(artifact.read_bytes()).hexdigest() == digest, artifact
    print('Verified historical source archive:', digest)
PY
printf 'Tool installation completed; project proof replay and final audits remain separate.\n'
