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
test "$(uname -s)" = Linux
test "$(uname -m)" = x86_64
for executable in git curl python3 gcc make ar patch pkg-config dpkg-deb; do command -v "$executable"; done
pkg-config --exists gmp
test -f /usr/include/pcre2.h
# m4 is a build prerequisite; install the verified Debian archive without root.
# Its SHA256 was checked against Debian's signature-verified trixie index.
m4_archive="$proof_root/cloud-bootstrap/m4_1.4.19-8_amd64.deb"
if [[ ! -f "$m4_archive" ]]; then
  curl --fail --location --retry 3 https://deb.debian.org/debian/pool/main/m/m4/m4_1.4.19-8_amd64.deb -o "$run_dir/m4.download"
  printf '%s  %s\n' 221b3e224708c1da2a1a88b6824380593579b2254ae7d914afa14cbd5d343334 "$run_dir/m4.download" | sha256sum --check
  cp "$run_dir/m4.download" "$m4_archive"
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
  curl --fail --location --retry 3 https://github.com/ocaml/opam/releases/download/2.6.1/opam-2.6.1-x86_64-linux -o "$run_dir/opam.download"
  printf '%s  %s\n' "$opam_digest" "$run_dir/opam.download" | sha256sum --check
  cp "$run_dir/opam.download" "$opam_bin"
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
python3 -I - "$OPAMROOT" "$opam_repo" <<'PY'
import hashlib, pathlib, re, sys
root, source = map(pathlib.Path, sys.argv[1:])
repository_config = (root / 'repo/repos-config').read_text()
expected = f'opam-version: "2.0" repositories: "default" {{"file://{source}"}}'
if ' '.join(repository_config.split()) != expected:
    raise RuntimeError('Preserving opam root: repository configuration differs from the pinned local default.')
if not re.search(r'^repositories:\s*"default"\s*$', (root / 'config').read_text(), re.M):
    raise RuntimeError('Preserving opam root: global repository selection is not the pinned default.')
switch = root / 'conleche-linux/.opam-switch/switch-config'
if switch.is_file() and re.search(r'^repositories:', switch.read_text(), re.M):
    raise RuntimeError('Preserving opam switch: explicit repository selection requires review.')
cached = root / 'repo/default'
def inventory(base):
    paths = [base / 'repo'] + list((base / 'packages').rglob('*'))
    if any(p.is_symlink() for p in paths):
        raise RuntimeError('Symlinked opam metadata requires review.')
    return {str(p.relative_to(base)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in paths if p.is_file()}
actual, pinned = inventory(cached), inventory(source)
if actual != pinned:
    raise RuntimeError('Preserving opam root: cached package metadata differs from the pinned checkout.')
print('Verified pinned cached opam metadata files:', len(pinned))
PY
if ! "$opam_bin" switch list --short | rg -x -q conleche-linux; then
  "$opam_bin" switch create conleche-linux ocaml-base-compiler.5.4.1 --jobs=1 --yes
fi
switch_pins=$("$opam_bin" pin list --switch=conleche-linux --short)
test -z "$switch_pins" || { echo 'Preserving switch with package pins; review required.' >&2; exit 1; }
if [[ -d "$OPAMROOT/conleche-linux/.opam-switch/overlay" ]] &&
   [[ -n "$(find "$OPAMROOT/conleche-linux/.opam-switch/overlay" -mindepth 1 -print -quit)" ]]; then
  echo 'Preserving switch with package overlays; review required.' >&2
  exit 1
fi
rocq_requirements=(ocaml-base-compiler.5.4.1 rocq-runtime.9.2.0 rocq-core.9.2.0
  rocq-stdlib.9.2.0 coq-core.9.2.0 zarith.1.14 dune.3.23.1 ocamlfind.1.9.8)
hol_requirements=(camlp5.8.05.03 camlp-streams.5.0.1 camlp5-buildscripts.0.06 bos.0.2.1)
# Preserve every installed version during each subsequent solver transaction.
# Listing failures or unexpected rows must not silently discard constraints.
freeze_installed_packages() {
  local installed_table retained_text
  installed_table=$("$opam_bin" list --switch=conleche-linux --installed --columns=name,version --short)
  retained_text=$(python3 -I -c '
import sys
for line in sys.stdin:
    fields = line.split()
    if not fields:
        continue
    if len(fields) != 2:
        raise RuntimeError("Unexpected installed package row")
    print(fields[0] + "." + fields[1])
' <<< "$installed_table")
  test -n "$retained_text"
  mapfile -t retained_requirements <<< "$retained_text"
}
freeze_installed_packages
# m4 lives in the verified user prefix, so dpkg's system package database does
# not list it. Skip only OS-package discovery; executable/conf-* checks remain.
"$opam_bin" install --switch=conleche-linux --no-depexts --yes --jobs=1 "${retained_requirements[@]}" "${rocq_requirements[@]}"
opam_activation=$("$opam_bin" env --switch=conleche-linux --set-switch)
eval "$opam_activation"
test "$(ocamlc -version)" = 5.4.1
python3 -I - --proof-root "$proof_root" <<'CLOUD_MIRROR_PY'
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
            ('jsonm', '1.0.2'), ('uutf', '1.0.4'),
        ):
            metadata = packages / name / f'{name}.{version}' / 'opam'
            source = metadata.read_text()
            block = source[source.index('url {'):]
            hashes = re.findall(r'"(sha256|sha512)=([0-9a-f]+)"', block)
            if not hashes:
                raise RuntimeError(f'No trusted checksums in {metadata}')
            paths = [cache / alg / digest[:2] / digest for alg, digest in hashes]
            if all(p.is_file() and hashlib.new(alg, p.read_bytes()).hexdigest() == digest
                   for p, (alg, digest) in zip(paths, hashes)):
                records.append({'package': f'{name}.{version}', 'state': 'verified_existing_cache',
                                'checksums': dict(hashes)})
                continue
            source_name = name if name in ('jsonm', 'uutf') else f'ocaml-{name}'
            url = (f'https://deb.debian.org/debian/pool/main/{source_name[0]}/{source_name}/'
                   f'{source_name}_{version}.orig.tar.bz2')
            downloaded = run / f'{name}-{version}.tar.bz2'
            subprocess.run(['curl', '--fail', '--location', '--retry', '3',
                            url, '-o', str(downloaded)], check=True)
            data = downloaded.read_bytes()
            for alg, digest in hashes:
                if hashlib.new(alg, data).hexdigest() != digest:
                    raise RuntimeError(f'Mirror mismatch: {url}')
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
cat > "$run_dir/recover_fpath_archive.py" <<'CLOUD_FPATH_PY'
#!/usr/bin/env python3
"""Reproduce the exact official fpath0.7.3 archive; verify original opam hashes.

The original erratique download is network-blocked in the initial Cloud policy.
This uses the maintainer's exact GitHub tag source and the historical topkg
reproducible-distribution encoding. Nothing is installed unless BOTH original
opam checksums match. No opam metadata or expected checksum is changed.
"""
import argparse
import bz2
import datetime
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import tarfile
import tempfile

TAG_URL = 'https://codeload.github.com/dbuenzli/fpath/tar.gz/refs/tags/v0.7.3'
TAG_SHA256 = 'a61b508d847a15985a4aea6f80e36321506567deba482b8556dcd791865fc3ba'
TAG_COMMIT = '058ee28c067671e89bae819a6caf079add899812'
EXPECTED = {'sha256': '12b08ff192d037d9b6d69e9ca19d1d385184f20b3237c27231e437ac81ace70f',
            'md5': '0740b530e8fed5b0adc5eee8463cfc2f'}
MTIME = 1599552858
EXCLUDE = {'.git', '.gitignore', '.gitattributes', '.hg', '.hgignore', 'build',
           'Makefile', '_build', '.merlin', '.ocp-indent'}


def digest(data, algorithm='sha256'):
    return hashlib.new(algorithm, data).hexdigest()


def reproduce(path):
    if digest(path.read_bytes()) != TAG_SHA256:
        raise ValueError('source tag archive digest mismatch')
    files = {}
    with tarfile.open(path) as archive:
        for member in archive:
            if member.name.rstrip('/') == 'fpath-0.7.3' and member.isdir():
                continue
            if not member.name.startswith('fpath-0.7.3/'):
                raise ValueError('unexpected source archive prefix')
            name = member.name[len('fpath-0.7.3/'):].rstrip('/')
            if not name:
                continue
            if name in files or '..' in PurePosixPath(name).parts or PurePosixPath(name).is_absolute():
                raise ValueError('invalid or duplicate source path')
            if not (member.isfile() or member.isdir()) or member.mtime != MTIME:
                raise ValueError('unsupported source member metadata')
            data = archive.extractfile(member).read() if member.isfile() else b''
            files[name] = (member, data)
    # Exact topkg Readme -> opam description extraction for this pinned source.
    readme = files['README.md'][1].decode().splitlines()
    lines = readme[2:readme.index('## Installation')]
    while lines and not lines[-1]:
        lines.pop()
    lines = [s for s in lines if not s.startswith(('Home page:', 'Homepage:', 'Contact:', '%%VERSION'))]
    description = '\n'.join(lines)
    opam_adds = 'synopsis: """File system paths for OCaml"""\ndescription: """\\\n' + description + '"""\n'
    watermarks = {'NAME': 'fpath', 'VERSION': 'v0.7.3', 'VERSION_NUM': '0.7.3',
                  'PKG_HOMEPAGE': 'https://erratique.ch/software/fpath'}
    chunks = []
    for name, (member, data) in sorted(files.items()):
        if name in EXCLUDE:
            continue
        for key, value in watermarks.items():
            data = data.replace(('%%' + key + '%%').encode(), value.encode())
        if name == 'opam':
            data = ('version: "0.7.3"\n' + opam_adds).encode() + data
        filename = ('fpath-0.7.3/' + name).encode()
        if len(filename) > 100:
            raise ValueError('unexpected long source filename')
        header = bytearray(512)
        header[:len(filename)] = filename
        def octal(offset, length, value):
            encoded = f'{value:0{length - 1}o}'.encode()
            if len(encoded) != length - 1:
                raise ValueError('ustar field overflow')
            header[offset:offset + length - 1] = encoded
        octal(100, 8, 0o775 if member.isdir() or member.mode & 0o100 else 0o664)
        octal(108, 8, 0)
        octal(116, 8, 0)
        octal(124, 12, len(data))
        octal(136, 12, MTIME)
        header[148:156] = b'        '
        header[156:157] = b'5' if member.isdir() else b'0'
        header[257:262] = b'ustar'
        header[263:265] = b'00'
        # Historical topkg writes devmajor and devminor at the SAME offset.
        # Matching the trusted original bytes requires preserving this encoding.
        octal(329, 8, 0)
        octal(148, 9, sum(header))
        chunks += [header, data, bytes((-len(data)) % 512)]
    return bz2.compress(b''.join(chunks) + bytes(1024), compresslevel=9)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof-root', type=Path, required=True)
    parser.add_argument('--source-archive', type=Path)
    parser.add_argument('--cache', action='store_true', help='Insert ONLY checksum-matching bytes into the opam download cache')
    args = parser.parse_args()
    root = args.proof_root.resolve()
    evidence = root / 'cloud-bootstrap'
    evidence.mkdir(parents=True, exist_ok=True)
    run = Path(tempfile.mkdtemp(prefix='fpath-recovery-', dir=evidence))
    record = {'created_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
              'scope': 'exact dependency archive reconstruction; no proof acceptance',
              'full_port_complete': False, 'source_url': TAG_URL, 'source_commit': TAG_COMMIT,
              'source_archive_sha256': TAG_SHA256, 'expected_original_checksums': EXPECTED,
              'helper_sha256': digest(Path(__file__).read_bytes()), 'state': 'not_completed'}
    try:
        metadata = root / 'opam-repository/packages/fpath/fpath.0.7.3/opam'
        metadata_text = metadata.read_text()
        declared = dict(re.findall(r'"(sha256|md5)=([0-9a-f]+)"', metadata_text))
        if declared != EXPECTED:
            raise ValueError('pinned opam metadata checksums differ from exact expected original checksums')
        record['opam_metadata_sha256'] = digest(metadata.read_bytes())
        source = args.source_archive or run / 'fpath-v0.7.3-source.tar.gz'
        if args.source_archive is None:
            subprocess.run(['curl', '--fail', '--location', '--max-time', '60', TAG_URL,
                            '-o', str(source)], check=True)
        record['source_path'] = str(source.resolve())
        artifact = reproduce(source)
        actual = {algorithm: digest(artifact, algorithm) for algorithm in EXPECTED}
        record['actual_checksums'] = actual
        record['bytes'] = len(artifact)
        (run / 'candidate.tbz').write_bytes(artifact)
        if actual != EXPECTED:
            raise ValueError('reconstruction is NOT the original archive; refusing cache insertion')
        record['state'] = 'exact_original_archive_reconstructed'
        if args.cache:
            for algorithm, expected in EXPECTED.items():
                destination = root / 'opam/download-cache' / algorithm / expected[:2] / expected
                destination.parent.mkdir(parents=True, exist_ok=True)
                if destination.exists():
                    if destination.read_bytes() != artifact:
                        raise ValueError('existing cache file conflicts; preserving it')
                else:
                    with destination.open('xb') as stream:
                        stream.write(artifact)
            record['state'] = 'exact_original_archive_verified_and_cached'
    except Exception as exc:
        record['failure'] = f'{type(exc).__name__}: {exc}'
        raise
    finally:
        (run / 'receipt.json').write_text(json.dumps(record, indent=2, sort_keys=True) + '\n')
        print(run / 'receipt.json')


if __name__ == '__main__':
    main()
CLOUD_FPATH_PY
python3 -I "$run_dir/recover_fpath_archive.py" --proof-root "$proof_root" --cache
# not-ocamlfind lists xdot for its optional `package-graph -xdot` GUI.
# The inspected 0.15 source defaults that flag to false. No proof/build invokes
# that feature; actual conf-* package checks remain enabled, including m4.
freeze_installed_packages
"$opam_bin" install --switch=conleche-linux --no-depexts --yes --jobs=1 "${retained_requirements[@]}" "${rocq_requirements[@]}" "${hol_requirements[@]}"
"$opam_bin" list --installed --columns=name,version > "$run_dir/installed-packages.txt"
python3 -I - "$run_dir/installed-packages.txt" <<'PY'
import sys
actual = dict(line.split() for line in open(sys.argv[1]) if line.strip() and not line.startswith('#'))
for name, version in {
    'ocaml': '5.4.1', 'rocq-runtime': '9.2.0', 'rocq-core': '9.2.0',
    'rocq-stdlib': '9.2.0', 'coq-core': '9.2.0', 'camlp5': '8.05.03', 'zarith': '1.14',
    'camlp-streams': '5.0.1',
    'dune': '3.23.1', 'ocamlfind': '1.9.8', 'camlp5-buildscripts': '0.06', 'bos': '0.2.1',
}.items():
    if actual.get(name) != version:
        raise RuntimeError(f'Incorrect installed version for {name}: {actual.get(name)}; expected {version}')
PY
"$opam_bin" switch export "$run_dir/switch.export"
ocamlc -version
coqc --version
coqchk --version
camlp5r -v
python3 -I - "$OPAMROOT" <<'PY'
import hashlib, pathlib, sys
root = pathlib.Path(sys.argv[1])
for digest in (
    'd4528517aaa1a44b8e2b1bc109a1ed0a5e0014f3ddc4feb8906b11a7e063e89a',
    'a45280ab4fbaac7540b136a6b073b4a6db15739ec1e149bded43fa6f4fc25f20',
):
    artifact = root / 'download-cache/sha256' / digest[:2] / digest
    if not artifact.is_file():
        raise RuntimeError(f'Missing pinned archive: {artifact}')
    if hashlib.sha256(artifact.read_bytes()).hexdigest() != digest:
        raise RuntimeError(f'Pinned archive hash mismatch: {artifact}')
    print('Verified historical source archive:', digest)
PY
printf 'Tool installation completed; project proof replay and final audits remain separate.\n'

# Exact isolated Lean distributions and bundled C23 compiler; no project proof replay.
native_setup_script=/workspace/.proof-native/cloud-bootstrap/install-native-be3e490c.py
if [[ ! -e "$native_setup_script" ]]; then
  cat > "$native_setup_script" <<'CLOUD_NATIVE_INSTALLER_BE3E490C'
#!/usr/bin/env python3
"""Install the two pinned Lean distributions and their bundled native compiler.

Downloads/extraction only: this does not build or accept project proofs. Use the
separate exclusive-job validation after the parent releases the proof slot.
"""
import argparse
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import shlex
import subprocess
import tarfile
import tempfile

PINS = [
    {
        "key": "conleche", "repository": "leanprover/lean4", "tag": "v4.35.0",
        "directory": "lean-4.35.0-linux", "size": 594481375,
        "sha256": "7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d",
        "lean_version": "4.35.0", "lean_commit": "eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
        "clang_version": "23.1.0", "clang_commit": "ea7d852a70e8bdfaf601d6626a760f9771b2c4b4",
    },
    {
        "key": "conagua", "repository": "leanprover/lean4-nightly", "tag": "nightly-2026-10-20",
        "directory": "lean-4.37.0-nightly-2026-10-20-linux", "size": 605767847,
        "sha256": "f599e811953bce1e0fdee5a11dd3dd4e07635ae8db484e898502470667b2db09",
        "lean_version": "4.37.0-nightly-2026-10-20", "lean_commit": "c260aee449e6bda694d253413ba713249803b4cb",
        "clang_version": "23.1.3", "clang_commit": "0d261d1ca552c95a8f007e061c787ac7132fbcbc",
    },
]


def sha(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def run(argv, log):
    with log.open("w") as out:
        subprocess.run(argv, stdout=out, stderr=subprocess.STDOUT, check=True)


def safe_destination(path):
    """Refuse symlinked cache/install parents instead of following them."""
    path = path.absolute()
    for parent in reversed(path.parents):
        if parent.is_symlink() or (parent.exists() and not parent.is_dir()):
            raise RuntimeError("Unsafe destination parent: " + str(parent))
    if path.is_symlink():
        raise RuntimeError("Symlinked destination: " + str(path))
    return path


def verify_extraction(archive, parent, top):
    """Bind every extracted file/link to the verified archive, including resumes."""
    inventory = {}
    expected_paths = set()
    decompressor = subprocess.Popen(["zstd", "-dc", str(archive)], stdout=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=decompressor.stdout, mode="r|") as source:
            for member in source:
                relative = PurePosixPath(member.name)
                if relative.is_absolute() or ".." in relative.parts or relative.parts[0] != top:
                    raise RuntimeError("Unsafe or unexpected archive member: " + member.name)
                if str(relative) in expected_paths:
                    raise RuntimeError("Duplicate archive member: " + member.name)
                expected_paths.add(str(relative))
                target = parent / member.name
                for ancestor in target.parents:
                    if ancestor == parent:
                        break
                    if ancestor.is_symlink():
                        raise RuntimeError("Symlinked archive-member parent: " + member.name)
                target.parent.resolve().relative_to(parent.resolve())
                if member.isdir():
                    if not target.is_dir() or target.is_symlink():
                        raise RuntimeError("Missing/non-directory archive member: " + member.name)
                elif member.issym():
                    if not target.is_symlink() or os.readlink(target) != member.linkname:
                        raise RuntimeError("Symlink differs from archive: " + member.name)
                    target.resolve().relative_to(parent / top)
                    inventory[member.name] = {"symlink": member.linkname}
                elif member.isfile():
                    if target.is_symlink() or not target.is_file() or target.stat().st_size != member.size:
                        raise RuntimeError("Missing/different archive file: " + member.name)
                    expected = hashlib.file_digest(source.extractfile(member), "sha256").hexdigest()
                    if sha(target) != expected:
                        raise RuntimeError("Extracted bytes differ from archive: " + member.name)
                    if member.mode & 0o100 and not os.access(target, os.X_OK):
                        raise RuntimeError("Missing executable permission: " + member.name)
                    inventory[member.name] = {"sha256": expected, "size": member.size}
                else:
                    raise RuntimeError("Unsupported archive member type: " + member.name)
        if decompressor.wait() != 0:
            raise RuntimeError("Archive decompression failed")
        actual_paths = {top} | {str(p.relative_to(parent)) for p in (parent / top).rglob("*")}
        if actual_paths != expected_paths:
            raise RuntimeError("Unexpected or missing paths in extracted distribution")
    finally:
        if decompressor.poll() is None:
            decompressor.terminate()
            decompressor.wait()
        decompressor.stdout.close()
    return inventory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof-root", type=Path,
                        default=Path(__file__).resolve().parents[3] / ".proof-native")
    args = parser.parse_args()
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError("Pinned distributions require Linux x86_64")
    for name, value in os.environ.items():
        if value and (name.startswith("LD_") or name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT")):
            raise RuntimeError("Unexpected runtime/library override: " + name)
    root = safe_destination(args.proof_root.absolute() / "native-tools")
    downloads, distributions = root / "downloads", root / "lean"
    for directory in (downloads, distributions, root / "bin"):
        safe_destination(directory)
    downloads.mkdir(parents=True, exist_ok=True)
    distributions.mkdir(exist_ok=True)
    lock = safe_destination(root / "install.lock").open("a")
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    receipt_dir = Path(tempfile.mkdtemp(prefix="install-" + stamp + "-", dir=root))
    receipt = {"full_port_complete": False, "project_builds_run": False,
               "installer_sha256": sha(Path(__file__)), "pins": PINS, "distributions": {}}
    try:
        for pin in PINS:
            filename = pin["directory"] + ".tar.zst"
            archive = downloads / filename
            safe_destination(archive)
            if not archive.exists():
                partial = receipt_dir / (filename + ".partial")
                url = f'https://github.com/{pin["repository"]}/releases/download/{pin["tag"]}/{filename}'
                run(["curl", "--fail", "--location", "--retry", "3", url, "-o", str(partial)],
                    receipt_dir / (pin["key"] + "-download.log"))
                if partial.stat().st_size != pin["size"] or sha(partial) != pin["sha256"]:
                    raise RuntimeError("Downloaded distribution checksum/size mismatch")
                partial.rename(archive)
            if archive.stat().st_size != pin["size"] or sha(archive) != pin["sha256"]:
                raise RuntimeError("Cached distribution checksum/size mismatch")
            destination = distributions / pin["directory"]
            safe_destination(destination)
            if not destination.exists():
                stage = Path(tempfile.mkdtemp(prefix="extract-", dir=root))
                run(["tar", "--zstd", "--no-same-owner", "-xf", str(archive), "-C", str(stage)],
                    receipt_dir / (pin["key"] + "-extraction.log"))
                verify_extraction(archive, stage, pin["directory"])
                (stage / pin["directory"]).rename(destination)
                stage.rmdir()
            inventory = verify_extraction(archive, distributions, pin["directory"])
            inventory_path = receipt_dir / (pin["key"] + "-inventory.json")
            inventory_path.write_text(json.dumps(inventory, sort_keys=True, indent=2) + "\n")
            for tool in ("lean", "lake", "clang", "ld.lld", "llvm-ar"):
                run([str(destination / "bin" / tool), "--version"],
                    receipt_dir / (pin["key"] + "-" + tool + "-version.txt"))
                run(["ldd", str(destination / "bin" / tool)],
                    receipt_dir / (pin["key"] + "-" + tool + "-dynamic-libraries.txt"))
                if "not found" in (receipt_dir / (pin["key"] + "-" + tool + "-dynamic-libraries.txt")).read_text():
                    raise RuntimeError("Missing dynamic runtime library")
            lean_text = (receipt_dir / (pin["key"] + "-lean-version.txt")).read_text()
            clang_text = (receipt_dir / (pin["key"] + "-clang-version.txt")).read_text()
            if f'version {pin["lean_version"]},' not in lean_text or pin["lean_commit"] not in lean_text:
                raise RuntimeError("Wrong Lean runtime version")
            if f'clang version {pin["clang_version"]} ' not in clang_text or pin["clang_commit"] not in clang_text:
                raise RuntimeError("Wrong Clang runtime version")
            receipt["distributions"][pin["key"]] = {
                "path": str(destination), "archive_sha256": pin["sha256"],
                "inventory_sha256": sha(inventory_path), "inventory_entries": len(inventory),
            }
            print("Verified extraction and runtime metadata:", pin["key"], flush=True)
        wrappers = root / "bin"
        safe_destination(wrappers)
        wrappers.mkdir(exist_ok=True)
        clang = distributions / PINS[1]["directory"] / "bin/clang"
        wrapper = wrappers / "cc"
        safe_destination(wrapper)
        clang_headers = distributions / PINS[1]["directory"] / "include/clang"
        wrapper_text = ("#!/bin/sh\nexec " + shlex.quote(str(clang)) + " -isystem " +
                        shlex.quote(str(clang_headers)) + ' "$@"\n')
        if wrapper.exists():
            if not wrapper.is_file() or wrapper.read_text() != wrapper_text or not os.access(wrapper, os.X_OK):
                raise RuntimeError("Preserving conflicting/non-executable cc wrapper")
        else:
            with tempfile.NamedTemporaryFile(mode="w", prefix="cc-", dir=wrappers, delete=False) as temporary:
                temporary.write(wrapper_text)
                temporary.flush()
                os.fsync(temporary.fileno())
                os.fchmod(temporary.fileno(), 0o700)
            os.replace(temporary.name, wrapper)
        receipt["cc_wrapper_sha256"] = sha(wrapper)
        receipt["status"] = "installed; compilation/project validation still required"
    except BaseException as error:
        receipt["status"] = "failed"
        receipt["error"] = type(error).__name__ + ": " + str(error)
        raise
    finally:
        (receipt_dir / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        print("Receipt:", receipt_dir, flush=True)


if __name__ == "__main__":
    main()
CLOUD_NATIVE_INSTALLER_BE3E490C
fi
printf '%s  %s\n' be3e490cb01f15e25b09b8cbad3e0e9b799f49116a6bf5fcf9c0a5a5d744f50b "$native_setup_script" | sha256sum --check
python3 -I "$native_setup_script" --proof-root /workspace/.proof-native
