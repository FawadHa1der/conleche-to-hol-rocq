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
      ocamlc -w -a -safe-string -c \
        -pp "camlp5r -I $CAMLP5LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo" \
        -I "$OCAMLLIB" -I "$CAMLP5LIB" -I "${STREAMS_DIR:-$OCAMLLIB}" pa_j.ml
    fi

    if [ ! -f "bignum.cmo" ]; then
      echo "  [2/4] Building arbitrary-precision arithmetic wrapper (bignum.cmo)..."
      ocamlc -w -a -I "$OCAMLLIB" -I "$ZARITH_DIR" -c -o bignum.cmo bignum_zarith.ml
    fi

    if [ ! -f "hol_loader.cmo" ]; then
      echo "  [3/4] Building HOL Light file loader (hol_loader.cmo)..."
      ocamlc -w -a -I "$OCAMLLIB" -c hol_loader.ml -o hol_loader.cmo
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
      ocamlc -w -a -I "$OCAMLLIB" -I "$OCAMLLIB/unix" -I "$ZARITH_DIR" -I "$HOLLIGHT_DIR" \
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
CACHE_DIR="/tmp/con_agua_build_cache"
mkdir -p "$CACHE_DIR"
BIN_OUT="$(mktemp /tmp/verify_con_agua.XXXXXX)"
trap 'rm -f "$BIN_OUT" "$SCRIPT_DIR/con_agua.cmi" "$SCRIPT_DIR/con_agua.cmo" "$SCRIPT_DIR/tests.cmi" "$SCRIPT_DIR/tests.cmo"' EXIT

echo "1. Checking for forbidden axiom/cheat primitives (mk_thm / new_axiom)..."
if grep -nE '\b(mk_thm|new_axiom)\b' "$SCRIPT_DIR/con_agua.ml" "$SCRIPT_DIR/tests.ml"; then
  echo "ERROR: Found forbidden mk_thm or new_axiom in con-agua-hol-light!"
  exit 1
fi
echo "   PASS: Zero mk_thm or new_axiom calls in con-agua-hol-light."

echo "2. Compiling con_leche.ml (if needed), con_agua.ml, and tests.ml against HOL Light kernel..."
if [ ! -f "$CACHE_DIR/con_leche.cmo" ] || [ ! -f "$CACHE_DIR/con_leche.cmi" ] || [ "$CON_LECHE_DIR/con_leche.ml" -nt "$CACHE_DIR/con_leche.cmo" ]; then
  cp -f "$CON_LECHE_DIR/con_leche.ml" "$CACHE_DIR/con_leche.ml"
  ocamlc -g -w -a -I "$OCAMLLIB" -I "$OCAMLLIB/stublibs" -I "$OCAMLLIB/unix" -I "$ZARITH_DIR" -I "$HOLLIGHT_DIR" \
    -open Hol_loader -open Hol_fast \
    -pp "camlp5r -I $CAMLP5LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo" \
    -c "$CACHE_DIR/con_leche.ml"
fi

ocamlc -g -w -a -I "$OCAMLLIB" -I "$OCAMLLIB/stublibs" -I "$OCAMLLIB/unix" -I "$ZARITH_DIR" -I "$HOLLIGHT_DIR" -I "$CACHE_DIR" \
  -open Hol_loader -open Hol_fast -open Con_leche \
  -pp "camlp5r -I $CAMLP5LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo" \
  -c "$SCRIPT_DIR/con_agua.ml"

ocamlc -g -w -a -I "$OCAMLLIB" -I "$OCAMLLIB/stublibs" -I "$OCAMLLIB/unix" -I "$ZARITH_DIR" -I "$HOLLIGHT_DIR" -I "$CACHE_DIR" -I "$SCRIPT_DIR" \
  -open Hol_loader -open Hol_fast -open Con_leche -open Con_agua \
  -pp "camlp5r -I $CAMLP5LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo" \
  -c "$SCRIPT_DIR/tests.ml"

ocamlc -g -w -a -I "$OCAMLLIB" -I "$OCAMLLIB/stublibs" -I "$OCAMLLIB/unix" -I "$ZARITH_DIR" -I "$HOLLIGHT_DIR" -I "$CACHE_DIR" -I "$SCRIPT_DIR" \
  unix.cma zarith.cma "$HOLLIGHT_DIR/bignum.cmo" "$HOLLIGHT_DIR/hol_loader.cmo" "$HOLLIGHT_DIR/hol_fast.cmo" \
  "$CACHE_DIR/con_leche.cmo" "$SCRIPT_DIR/con_agua.cmo" "$SCRIPT_DIR/tests.cmo" \
  -o "$BIN_OUT"

echo "3. Executing ConAgua HOL Light proof verification and executable test suite..."
ocamlrun -I "$OCAMLLIB/stublibs" -I "$ZARITH_DIR" "$BIN_OUT"
