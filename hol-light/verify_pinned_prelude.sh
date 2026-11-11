#!/usr/bin/env bash
# Replays the exact pinned prelude in the HOL kernel. An optional retained
# verify.sh build supplies compiled code only; every theorem executes again.
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
HOLLIGHT_DIR="${HOLLIGHT_DIR:-/usr/share/hol-light}"
PRELUDE_BUILD="$(mktemp -d "${TMPDIR:-/tmp}/verify-pinned-prelude.XXXXXX")"
echo "Retained pinned prelude build: $PRELUDE_BUILD"
cp "$0" "$PRELUDE_BUILD/verify_pinned_prelude.sh.snapshot"
if [ "$#" -gt 1 ]; then
  echo "usage: $0 [retained-verify-build]" >&2
  exit 2
fi
if [ "$#" -eq 1 ]; then
  BASE_BUILD="$1"
else
  HOL_KEEP_BUILD=1 "$SCRIPT_DIR/verify.sh" | tee "$PRELUDE_BUILD/base-replay.log"
  BASE_BUILD="$(sed -n 's/^Retained HOL replay build: //p' "$PRELUDE_BUILD/base-replay.log" | tail -n 1)"
fi
# Read the recorded compilation order and require its source snapshot to match
# the working tree. This rejects a stale supplied build before proof execution.
python3 - "$SCRIPT_DIR" "$BASE_BUILD" "$PRELUDE_BUILD" <<'PY'
import pathlib,re,shutil,sys
src,base,out=map(pathlib.Path,sys.argv[1:])
runner=(base/'verify.sh.snapshot').read_bytes()
assert runner==(src/'verify.sh').read_bytes(), 'retained runner differs from current sources'
foundation=(src/'build_foundation.sh').read_text()
mods=re.search(r'for module in (.*?); do',foundation).group(1).split()
mods+=['Con_leche']+re.search(r'for frontend_module in (.*?); do',runner.decode()).group(1).split()
for mod in mods:
    name=mod.lower()+'.ml'
    if mod!='Compute_runtime':
        assert (base/name).read_bytes()==(src/name).read_bytes(), name
    for suffix in ['.ml','.cmi','.cmo']:
        shutil.copyfile(base/(mod.lower()+suffix),out/(mod.lower()+suffix))
shutil.copyfile(base/'verify.sh.snapshot',out/'verify.sh.snapshot')
shutil.copyfile(src/'build_foundation.sh',out/'build_foundation.sh.snapshot')
(out/'modules.txt').write_text('\n'.join(mods)+'\n')
PY
OCAML_LIB="$(ocamlc -where)"
CAMLP5_LIB="$(camlp5 -where)"
ZARITH_LIB="$(ocamlfind query zarith)"
PP="camlp5r -I $CAMLP5_LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo"
objects=()
opens=(-open Hol_loader -open Hol_fast)
while IFS= read -r module; do
  source_base="$(printf '%s' "$module" | tr '[:upper:]' '[:lower:]')"
  objects+=("$PRELUDE_BUILD/$source_base.cmo")
  opens+=(-open "$module")
done < "$PRELUDE_BUILD/modules.txt"
for module in Source_prelude_lines Source_prelude_eager Source_prelude_eager_run Source_prelude_checked_records Source_prelude_checked; do
  source_base="$(printf '%s' "$module" | tr '[:upper:]' '[:lower:]')"
  cp "$SCRIPT_DIR/$source_base.ml" "$PRELUDE_BUILD/$source_base.ml"
  ocamlc -g -w -a -I "$OCAML_LIB/unix" -I "$ZARITH_LIB" -I "$HOLLIGHT_DIR" -I "$PRELUDE_BUILD" \
    "${opens[@]}" -pp "$PP" -c "$PRELUDE_BUILD/$source_base.ml"
  objects+=("$PRELUDE_BUILD/$source_base.cmo")
  opens+=(-open "$module")
done
ocamlc -g -w -a -I "$OCAML_LIB/unix" -I "$ZARITH_LIB" -I "$HOLLIGHT_DIR" \
  unix.cma zarith.cma "$HOLLIGHT_DIR/bignum.cmo" "$HOLLIGHT_DIR/hol_loader.cmo" "$HOLLIGHT_DIR/hol_fast.cmo" \
  "${objects[@]}" -o "$PRELUDE_BUILD/verify"
if [ "${HOL_PRELUDE_COMPILE_ONLY:-0}" = 1 ]; then
  echo "Compiled only; pinned prelude proof execution was not requested."
  exit 0
fi
ocamlrun -I "$ZARITH_LIB" "$PRELUDE_BUILD/verify"
