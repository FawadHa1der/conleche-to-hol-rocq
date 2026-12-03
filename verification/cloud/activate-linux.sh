# Source this file from bash. No services are required for proof development.
proof_activation_repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
proof_activation_root=${PROOF_NATIVE_ROOT:-"$(dirname -- "$proof_activation_repo")/.proof-native"}
export OPAMROOT="$proof_activation_root/opam" OPAMJOBS=1
export PATH="$proof_activation_root/system-tools/usr/bin:$PATH"
proof_activation_env=$("$proof_activation_root/cloud-bootstrap/opam" env --switch=conleche-linux --set-switch) || {
  echo 'Pinned Linux opam switch is unavailable; run install-linux.sh first.' >&2
  return 1
}
eval "$proof_activation_env"
if [[ "$OPAM_SWITCH_PREFIX" != "$proof_activation_root/opam/conleche-linux" ]]; then
  echo 'Unexpected Linux opam switch prefix; activation refused.' >&2
  return 1
fi
export ROCQLIB="$OPAM_SWITCH_PREFIX/lib/coq" COQLIB="$OPAM_SWITCH_PREFIX/lib/coq"
export ROCQRUNTIMELIB="$OPAM_SWITCH_PREFIX/lib/rocq-runtime"
export OCAMLLIB="$OPAM_SWITCH_PREFIX/lib/ocaml" OCAMLPATH="$OPAM_SWITCH_PREFIX/lib"
export CAML_LD_LIBRARY_PATH="$OPAM_SWITCH_PREFIX/lib/stublibs"
unset proof_activation_repo proof_activation_root proof_activation_env
