#!/usr/bin/env bash
# Rebuild the pinned Linux tools. This does not replay or accept project proofs.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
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
python3 -I "$repo_root/verification/cloud/cache-linux-dependencies.py" --proof-root "$proof_root"
python3 -I "$repo_root/verification/cloud/recover_fpath_archive.py" --proof-root "$proof_root" --cache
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
