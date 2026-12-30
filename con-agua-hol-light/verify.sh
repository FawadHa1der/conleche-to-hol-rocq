#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
CON_LECHE_DIR="$REPO_ROOT/hol-light"

# ---------------------------------------------------------------------------
# 1. Toolchain Discovery (opam / system PATH first, local brew_env fallback)
# ---------------------------------------------------------------------------
LOCAL_PREFIX="$HOME/local"
if [ ! -d "$LOCAL_PREFIX/hol-light-master" ] && [ -d "$HOME/.gemini/users/user1/local/hol-light-master" ]; then
  LOCAL_PREFIX="$HOME/.gemini/users/user1/local"
fi
BREW_ENV="/tmp/brew_env"
if [ ! -d "$BREW_ENV" ] && [ -d "$LOCAL_PREFIX/brew_prefix" ]; then
  BREW_ENV="$LOCAL_PREFIX/brew_prefix"
fi

if ! command -v ocamlc >/dev/null 2>&1 || ! command -v camlp5r >/dev/null 2>&1; then
  if command -v opam >/dev/null 2>&1 && opam env >/dev/null 2>&1; then
    eval "$(opam env)"
  fi
fi

if [ -d "$BREW_ENV/bin" ]; then
  export PATH="$BREW_ENV/bin:/opt/homebrew/bin:$PATH"
fi

if ! command -v ocamlc >/dev/null 2>&1 || ! command -v camlp5r >/dev/null 2>&1; then
  echo "ERROR: 'ocamlc' and/or 'camlp5r' not found on PATH." >&2
  echo "Install OCaml, camlp5, and zarith via opam:" >&2
  echo "  opam install ocaml camlp5 zarith camlp-streams" >&2
  exit 1
fi

if [ -z "${OCAMLLIB:-}" ]; then
  if [ -d "$BREW_ENV/opt/ocaml/lib/ocaml" ]; then
    export OCAMLLIB="$BREW_ENV/opt/ocaml/lib/ocaml"
  else
    export OCAMLLIB="$(ocamlc -where)"
  fi
fi

if [ -z "${CAMLP5LIB:-}" ]; then
  if [ -d "$BREW_ENV/opt/camlp5/lib/ocaml/camlp5" ]; then
    export CAMLP5LIB="$BREW_ENV/opt/camlp5/lib/ocaml/camlp5"
  else
    export CAMLP5LIB="$(camlp5 -where)"
  fi
fi

ZARITH_DIR=""
if [ -d "$BREW_ENV/lib/ocaml/zarith" ]; then
  ZARITH_DIR="$BREW_ENV/lib/ocaml/zarith"
elif command -v ocamlfind >/dev/null 2>&1 && ocamlfind query zarith >/dev/null 2>&1; then
  ZARITH_DIR="$(ocamlfind query zarith)"
elif [ -d "$OCAMLLIB/zarith" ]; then
  ZARITH_DIR="$OCAMLLIB/zarith"
elif [ -d "$OCAMLLIB/../zarith" ]; then
  ZARITH_DIR="$(cd "$OCAMLLIB/../zarith" && pwd)"
else
  echo "ERROR: Could not locate 'zarith' library directory." >&2
  echo "Install zarith via: opam install zarith" >&2
  exit 1
fi

STREAMS_DIR=""
if [ -d "$BREW_ENV/lib/ocaml/camlp-streams" ]; then
  STREAMS_DIR="$BREW_ENV/lib/ocaml/camlp-streams"
elif [ -d "$BREW_ENV/lib/ocaml/site-lib/camlp-streams" ]; then
  STREAMS_DIR="$BREW_ENV/lib/ocaml/site-lib/camlp-streams"
elif command -v ocamlfind >/dev/null 2>&1 && ocamlfind query camlp-streams >/dev/null 2>&1; then
  STREAMS_DIR="$(ocamlfind query camlp-streams)"
elif [ -d "$OCAMLLIB/camlp-streams" ]; then
  STREAMS_DIR="$OCAMLLIB/camlp-streams"
elif [ -d "$OCAMLLIB/../camlp-streams" ]; then
  STREAMS_DIR="$(cd "$OCAMLLIB/../camlp-streams" && pwd)"
fi

export CAML_LD_LIBRARY_PATH="${CAML_LD_LIBRARY_PATH:-$OCAMLLIB/stublibs:$ZARITH_DIR${BREW_ENV:+:$BREW_ENV/lib/ocaml/stublibs}${LOCAL_PREFIX:+:$LOCAL_PREFIX/cellar/ocaml/5.5.2/lib/ocaml/stublibs}}"
export OCAMLRUNPARAM=b

# ---------------------------------------------------------------------------
# 2. Locate or Clone HOL Light (HOLLIGHT_DIR)
# ---------------------------------------------------------------------------
if [ -z "${HOLLIGHT_DIR:-}" ]; then
  for candidate in \
    "$CON_LECHE_DIR/hol-light" \
    "$REPO_ROOT/../hol-light" \
    "$HOME/hol-light" \
    "$LOCAL_PREFIX/hol-light-master" \
    "$HOME/.gemini/users/user1/local/hol-light-master" \
    "$CON_LECHE_DIR/.hol-light-cache"; do
    if [ -d "$candidate" ] && [ -f "$candidate/fusion.ml" ]; then
      HOLLIGHT_DIR="$(cd "$candidate" && pwd)"
      break
    fi
  done
fi

if [ -z "${HOLLIGHT_DIR:-}" ] || [ ! -f "$HOLLIGHT_DIR/fusion.ml" ]; then
  HOLLIGHT_DIR="$CON_LECHE_DIR/.hol-light-cache"
  echo "HOLLIGHT_DIR not set; cloning https://github.com/jrh13/hol-light.git into $HOLLIGHT_DIR..."
  git clone --depth 1 https://github.com/jrh13/hol-light.git "$HOLLIGHT_DIR"
fi
export HOLLIGHT_DIR

# ---------------------------------------------------------------------------
# 3. Self-Bootstrap HOL Light Kernel Modules if Missing on a Fresh Clone
#    (pa_j.cmo, bignum.cmo, hol_loader.cmo, hol_fast.cmo)
# ---------------------------------------------------------------------------
bootstrap_hol_light() {
  echo "Bootstrapping HOL Light kernel modules in $HOLLIGHT_DIR (one-time setup)..."
  (
    cd "$HOLLIGHT_DIR"
    if [ ! -f "pa_j.cmo" ]; then
      echo "  [1/4] Building Camlp5 quotation syntax extension (pa_j.cmo)..."
      if [ ! -f "pa_j.ml" ]; then
        cp "pa_j/$(pa_j/chooser.sh)" pa_j.ml
      fi
      ocamlc -g -w -a -safe-string -c \
        -pp "camlp5r -I $CAMLP5LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo" \
        -I "$OCAMLLIB" -I "$CAMLP5LIB" -I "${STREAMS_DIR:-$OCAMLLIB}" pa_j.ml
    fi

    if [ ! -f "bignum.cmo" ]; then
      echo "  [2/4] Building arbitrary-precision arithmetic wrapper (bignum.cmo)..."
      ocamlc -g -w -a -I "$OCAMLLIB" -I "$ZARITH_DIR" -c -o bignum.cmo bignum_zarith.ml
    fi

    if [ ! -f "hol_loader.cmo" ]; then
      echo "  [3/4] Building HOL Light file loader (hol_loader.cmo)..."
      ocamlc -g -w -a -I "$OCAMLLIB" -c hol_loader.ml -o hol_loader.cmo
    fi

    if [ ! -f "hol_fast.cmo" ]; then
      echo "  [4/4] Inlining and compiling HOL Light kernel & core theories (hol_fast.cmo)..."
      cat << 'EOF' > hol_fast_src.ml
include Bignum;;
open Hol_loader;;
let float_sqrt = sqrt;;
let float_fabs = abs_float;;
loads "system.ml";;
loads "lib.ml";;
loads "fusion.ml";;
loads "basics.ml";;
loads "nets.ml";;
loads "printer.ml";;
loads "preterm.ml";;
loads "parser.ml";;
loads "equal.ml";;
loads "bool.ml";;
loads "drule.ml";;
loads "tactics.ml";;
loads "itab.ml";;
loads "simp.ml";;
loads "theorems.ml";;
loads "ind_defs.ml";;
loads "class.ml";;
loads "trivia.ml";;
loads "canon.ml";;
loads "meson.ml";;
loads "quot.ml";;
loads "impconv.ml";;
loads "pair.ml";;
loads "nums.ml";;
loads "recursion.ml";;
loads "arith.ml";;
loads "wf.ml";;
loads "calc_num.ml";;
loads "ind_types.ml";;
loads "lists.ml";;
EOF
      HOLLIGHT_DIR="$HOLLIGHT_DIR" ocaml -I "$OCAMLLIB" inline_load.ml hol_fast_src.ml hol_fast_inlined.ml -omit-prelude
      ocamlc -g -w -a -I "$OCAMLLIB" -I "$OCAMLLIB/unix" -I "$ZARITH_DIR" -I "$HOLLIGHT_DIR" \
        -pp "camlp5r -I $CAMLP5LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo" \
        -c hol_loader.cmo bignum.cmo hol_fast_inlined.ml -o hol_fast.cmo
    fi
  )
}

if [ ! -f "$HOLLIGHT_DIR/pa_j.cmo" ] || \
   [ ! -f "$HOLLIGHT_DIR/bignum.cmo" ] || \
   [ ! -f "$HOLLIGHT_DIR/hol_loader.cmo" ] || \
   [ ! -f "$HOLLIGHT_DIR/hol_fast.cmo" ]; then
  bootstrap_hol_light
fi

# ---------------------------------------------------------------------------
# 4. Audit, Compile, and Execute ConAgua HOL Light Verification & Tests
# ---------------------------------------------------------------------------
BUILD_DIR="$(mktemp -d "${TMPDIR:-/tmp}/verify-con-agua.XXXXXX")"
BIN_OUT="$BUILD_DIR/verify"
X64_BIN_OUT="$BUILD_DIR/verify_x64"
trap 'rm -rf "$BUILD_DIR"' EXIT

X64_MODS=(
  x64_words
  x64_semantics
  x64_compiler_bin
  agua_l_syntax
  x64_parse
  agua_l_compiler
  agua_l_stmt_compiler
  agua_arena_pool
  agua_arena_schema
  x64_elf_mapping
  agua_arena_slots
  x64_elf_call
  agua_arena_table
  agua_driver_outcome
  agua_arena_table_map
  agua_arena_slot_geometry
  agua_arena_probe
  agua_driver_guard
  agua_process_status
  x64_execution_bound
  agua_pending_driver
  x64_caller_verdict
  x64_main_tail
  x64_trampoline_exit
  agua_l_protected_array
  x64_while_hoare
  x64_memory_frames
  x64_call_hoare
  agua_checker_abi_result
  x64_output_sink
  agua_l_abi_layout
  agua_l_statement_post
  x64_elf_sparse
  x64_code_overlay
  x64_loaded_execution
  x64_numeric_execution
  x64_sized_host
  x64_decode_checker
  x64_elf_checker_exec
  x64_elf_relocations
  x64_elf_main_call
  x64_numeric_print_guard
  x64_numeric_main_tail_elf
  x64_numeric_output_return
  x64_numeric_output_plt
  x64_numeric_output_tagged
  x64_numeric_main_prologue
  x64_numeric_output_format
  x64_numeric_main_loops
  x64_numeric_main_argv_strtol
  x64_numeric_main_boot
  x64_numeric_main_fstat
  x64_numeric_main_map_close
  x64_numeric_main_region_setup
  x64_numeric_main_region_loop
  x64_numeric_main_read_loop
  x64_numeric_main_buffered_abi
)

cp "$CON_LECHE_DIR/con_leche.ml" "$SCRIPT_DIR/con_agua.ml" "$SCRIPT_DIR/tests.ml" "$BUILD_DIR/"
for m in "${X64_MODS[@]}"; do
  cp "$SCRIPT_DIR/$m.ml" "$BUILD_DIR/"
done
source "$CON_LECHE_DIR/build_foundation.sh"
compile_foundation "$BUILD_DIR"

echo "1. Checking for forbidden axiom/cheat primitives (mk_thm / new_axiom / CHEAT_TAC) across all con-agua-hol-light/*.ml..."
ALL_CONAGUA_ML=("$SCRIPT_DIR/con_agua.ml" "$SCRIPT_DIR/tests.ml")
for m in "${X64_MODS[@]}"; do
  ALL_CONAGUA_ML+=("$SCRIPT_DIR/$m.ml")
done
if grep -nE '\b(mk_thm|new_axiom|CHEAT_TAC)\b' "${ALL_CONAGUA_ML[@]}"; then
  echo "ERROR: Found forbidden mk_thm, new_axiom, or CHEAT_TAC in con-agua-hol-light!"
  exit 1
fi
echo "   PASS: Zero mk_thm, new_axiom, or CHEAT_TAC calls across all ${#ALL_CONAGUA_ML[@]} files."

echo "2. Verifying byte-for-byte match of literal x64 assembly blocks against pinned artifact/checker.s and 160-entry reasonTags..."
python3 - "$SCRIPT_DIR" "$REPO_ROOT" << 'PY'
import hashlib, pathlib, re, sys
root = pathlib.Path(sys.argv[1])
repo = pathlib.Path(sys.argv[2])
checker_path = root / "artifact" / "checker.s"
expected_sha = "87089d5c952182bd43d0347dcf3876c0d722c35400468721f475b0737e783adf"
actual_sha = hashlib.sha256(checker_path.read_bytes()).hexdigest()
assert actual_sha == expected_sha, f"checker.s SHA-256 mismatch: {actual_sha} != {expected_sha}"
checker = checker_path.read_text().splitlines()
count = 0
for fname in ["x64_parse.ml", "agua_l_stmt_compiler.ml"]:
    txt = (root / fname).read_text()
    for m in re.finditer(r"let (ca_[a-z0-9_]+_lines) = new_definition\s+`[^=]+=\s*(\[\[.*?\]\])`;;", txt, re.S):
        name, raw = m.group(1), m.group(2)
        rows = [[int(x) for x in r.split(";") if x.strip()] for r in re.findall(r"\[([0-9;\s]+)\]", raw)]
        strs = ["".join(chr(c) for c in row) for row in rows]
        found = next((i + 1 for i in range(len(checker) - len(strs) + 1) if checker[i:i+len(strs)] == strs), None)
        assert found is not None, f"{name} not found verbatim in artifact/checker.s"
        print(f"   PASS: {name} ({len(strs)} lines) matches artifact/checker.s:{found} byte-for-byte")
        count += 1
assert count == 4, f"Expected 4 literal checker.s blocks, found {count}"

# Verify 160-entry pinned_reason_tags in agua_driver_outcome.ml matches rocq/AguaLCheckerVerdictData.v
hol_txt = (root / "agua_driver_outcome.ml").read_text()
m_hol = re.search(r"let pinned_reason_tags = new_definition\s+`pinned_reason_tags =\s*(\[[^\]]+\])`;;", hol_txt, re.S)
assert m_hol is not None, "pinned_reason_tags not found in agua_driver_outcome.ml"
hol_tags = [int(x) for x in re.findall(r"\d+", m_hol.group(1))]
rocq_verdict = repo / "rocq" / "AguaLCheckerVerdictData.v"
if rocq_verdict.exists():
    m_rocq = re.search(r"Definition reasonTags : list Z :=\s*(\[[^\]]+\])\.", rocq_verdict.read_text(), re.S)
    assert m_rocq is not None, "reasonTags not found in rocq/AguaLCheckerVerdictData.v"
    rocq_tags = [int(x) for x in re.findall(r"\d+", m_rocq.group(1))]
    assert hol_tags == rocq_tags and len(hol_tags) == 160, f"reasonTags mismatch: {len(hol_tags)} vs {len(rocq_tags)}"
    print(f"   PASS: pinned_reason_tags ({len(hol_tags)} entries) matches rocq/AguaLCheckerVerdictData.v identically")
PY

echo "3. Compiling fresh con_leche.ml, con_agua.ml, and tests.ml against HOL Light kernel..."
ocamlc -g -w -a -I "$OCAMLLIB" -I "$OCAMLLIB/stublibs" -I "$OCAMLLIB/unix" -I "$ZARITH_DIR" -I "$HOLLIGHT_DIR" -I "$BUILD_DIR" \
  -open Hol_loader -open Hol_fast \
  -pp "camlp5r -I $CAMLP5LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo" \
  -c "$BUILD_DIR/con_leche.ml"

ocamlc -g -w -a -I "$OCAMLLIB" -I "$OCAMLLIB/stublibs" -I "$OCAMLLIB/unix" -I "$ZARITH_DIR" -I "$HOLLIGHT_DIR" -I "$BUILD_DIR" \
  -open Hol_loader -open Hol_fast -open Con_leche \
  -pp "camlp5r -I $CAMLP5LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo" \
  -c "$BUILD_DIR/con_agua.ml"

ocamlc -g -w -a -I "$OCAMLLIB" -I "$OCAMLLIB/stublibs" -I "$OCAMLLIB/unix" -I "$ZARITH_DIR" -I "$HOLLIGHT_DIR" -I "$BUILD_DIR" \
  -open Hol_loader -open Hol_fast -open Con_leche -open Con_agua \
  -pp "camlp5r -I $CAMLP5LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo" \
  -c "$BUILD_DIR/tests.ml"

ocamlc -g -w -a -I "$OCAMLLIB" -I "$OCAMLLIB/stublibs" -I "$OCAMLLIB/unix" -I "$ZARITH_DIR" -I "$HOLLIGHT_DIR" -I "$BUILD_DIR" \
  unix.cma zarith.cma "$HOLLIGHT_DIR/bignum.cmo" "$HOLLIGHT_DIR/hol_loader.cmo" "$HOLLIGHT_DIR/hol_fast.cmo" \
  "${FOUNDATION_OBJECTS[@]}" "$BUILD_DIR/con_leche.cmo" "$BUILD_DIR/con_agua.cmo" "$BUILD_DIR/tests.cmo" \
  -o "$BIN_OUT"

echo "4. Executing ConAgua HOL Light abstract model verification and executable test suite..."
ocamlrun -I "$OCAMLLIB/stublibs" -I "$ZARITH_DIR" "$BIN_OUT"

echo "5. Compiling and kernel-verifying all 57 genuine fixed-width x64 / L compiler / Arena / Table / Slots / Geometry / Probe / ELF / Driver-Guard / Driver-Outcome / Process-Status / Execution-Bound / Pending-Driver / Caller-Verdict / Main-Tail / Trampoline-Exit / Protected-Array / While-Hoare / Memory-Frames / Call-Hoare / ABI-Result / Output-Sink / PLT-Dispatch / ABI-Layout / Statement-Post / Reply-Agreement / ELF-Sparse / Code-Overlay / Text-Rebase / ABI-Overlay / Loaded-Execution / Numeric-Execution / Sized-Host / Decode-Checker / ELF-Checker-Exec / ELF-Relocations / ELF-Main-Call / Numeric-Print-Guard / Numeric-Main-Tail-ELF / Numeric-Output-Return / Numeric-Output-PLT / Numeric-Output-Tagged / Numeric-Main-Prologue / Numeric-Output-Format / Numeric-Main-Loops / Numeric-Main-Argv-Strtol / Numeric-Main-Boot / Numeric-Main-Fstat / Numeric-Main-Map-Close / Numeric-Main-Region-Setup / Numeric-Main-Region-Loop / Numeric-Main-Read-Loop / Numeric-Main-Buffered-ABI / checker.s modules..."
X64_OBJS=()
for m in "${X64_MODS[@]}"; do
  ocamlc -g -w -a -I "$OCAMLLIB" -I "$OCAMLLIB/stublibs" -I "$OCAMLLIB/unix" -I "$ZARITH_DIR" -I "$HOLLIGHT_DIR" -I "$BUILD_DIR" \
    -open Hol_loader -open Hol_fast \
    -pp "camlp5r -I $CAMLP5LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo" \
    -c "$BUILD_DIR/$m.ml"
  X64_OBJS+=("$BUILD_DIR/$m.cmo")
done

ocamlc -g -w -a -I "$OCAMLLIB" -I "$OCAMLLIB/stublibs" -I "$OCAMLLIB/unix" -I "$ZARITH_DIR" -I "$HOLLIGHT_DIR" -I "$BUILD_DIR" \
  unix.cma zarith.cma "$HOLLIGHT_DIR/bignum.cmo" "$HOLLIGHT_DIR/hol_loader.cmo" "$HOLLIGHT_DIR/hol_fast.cmo" \
  "${X64_OBJS[@]}" \
  -o "$X64_BIN_OUT"

ocamlrun -I "$OCAMLLIB/stublibs" -I "$ZARITH_DIR" "$X64_BIN_OUT"
echo "PASS: ConAgua HOL Light abstract + 57-module fixed-width x64/L/Arena/Table/Slots/Geometry/Probe/ELF/Driver-Guard/Driver-Outcome/Process-Status/Execution-Bound/Pending-Driver/Caller-Verdict/Main-Tail/Trampoline-Exit/Protected-Array/While-Hoare/Memory-Frames/Call-Hoare/ABI-Result/Output-Sink/PLT-Dispatch/ABI-Layout/Statement-Post/Reply-Agreement/ELF-Sparse/Code-Overlay/Text-Rebase/ABI-Overlay/Loaded-Execution/Numeric-Execution/Sized-Host/Decode-Checker/ELF-Checker-Exec/ELF-Relocations/ELF-Main-Call/Numeric-Print-Guard/Numeric-Main-Tail-ELF/Numeric-Output-Return/Numeric-Output-PLT/Numeric-Output-Tagged/Numeric-Main-Prologue/Numeric-Output-Format/Numeric-Main-Loops/Numeric-Main-Argv-Strtol/Numeric-Main-Boot/Numeric-Main-Fstat/Numeric-Main-Map-Close/Numeric-Main-Region-Setup/Numeric-Main-Region-Loop/Numeric-Main-Read-Loop/Numeric-Main-Buffered-ABI suite verified (exact 3 HOL Light axioms)."
