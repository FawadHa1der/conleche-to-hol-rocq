# Source with one explicit argument: conleche or conagua. No global elan override.
native_activation_repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
native_activation_root=${PROOF_NATIVE_ROOT:-"$(dirname -- "$native_activation_repo")/.proof-native"}/native-tools
case "${1:-}" in
  conleche) native_activation_distribution=lean-4.35.0-linux ;;
  conagua) native_activation_distribution=lean-4.37.0-nightly-2026-10-20-linux ;;
  *) echo 'Source activate-native-tools.sh with conleche or conagua.' >&2; return 1 ;;
esac
if [[ -n "${LEAN_PATH:-}${LEAN_SRC_PATH:-}${LEAN_SYSROOT:-}" ]]; then
  echo 'Existing Lean library overrides require review before pinned activation.' >&2
  return 1
fi
if [[ ! -x "$native_activation_root/lean/$native_activation_distribution/bin/lean" ||
      ! -x "$native_activation_root/bin/cc" ]]; then
  echo 'Pinned native tools are missing; run install-native-tools.py first.' >&2
  return 1
fi
export PATH="$native_activation_root/bin:$native_activation_root/lean/$native_activation_distribution/bin:$PATH"
export CC="$native_activation_root/bin/cc"
# Upstream scripts/lake documents this as limiting Lake's pool and Lean threads.
export LEAN_NUM_THREADS=1 LAKE_COLD=1 LAKE_ARTIFACT_CACHE=false LAKE_RESTORE_ARTIFACTS=false
unset native_activation_repo native_activation_root native_activation_distribution
