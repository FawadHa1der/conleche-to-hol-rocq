#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LOCAL_PREFIX="$HOME/local"
if [ ! -d "$LOCAL_PREFIX/hol-light-master" ] && [ -d "$HOME/.gemini/users/user1/local/hol-light-master" ]; then
  LOCAL_PREFIX="$HOME/.gemini/users/user1/local"
fi
BREW_ENV="/tmp/brew_env"
if [ ! -d "$BREW_ENV" ] && [ -d "$LOCAL_PREFIX/brew_prefix" ]; then
  BREW_ENV="$LOCAL_PREFIX/brew_prefix"
fi
export PATH="$BREW_ENV/bin:/opt/homebrew/bin:$PATH"
if [ -d "$BREW_ENV/opt/ocaml/lib/ocaml" ]; then
  export OCAMLLIB="${OCAMLLIB:-$BREW_ENV/opt/ocaml/lib/ocaml}"
else
  export OCAMLLIB="${OCAMLLIB:-$BREW_ENV/lib/ocaml}"
fi
if [ -d "$BREW_ENV/opt/camlp5/lib/ocaml/camlp5" ]; then
  export CAMLP5LIB="${CAMLP5LIB:-$BREW_ENV/opt/camlp5/lib/ocaml/camlp5}"
else
  export CAMLP5LIB="${CAMLP5LIB:-$BREW_ENV/lib/ocaml/camlp5}"
fi
export CAML_LD_LIBRARY_PATH="${CAML_LD_LIBRARY_PATH:-$BREW_ENV/opt/ocaml/lib/ocaml/stublibs:$BREW_ENV/lib/ocaml/stublibs:$LOCAL_PREFIX/cellar/ocaml/5.5.2/lib/ocaml/stublibs:$BREW_ENV/lib/ocaml/zarith}"
export HOLLIGHT_DIR="${HOLLIGHT_DIR:-$LOCAL_PREFIX/hol-light-master}"
ZARITH_DIR="$BREW_ENV/lib/ocaml/zarith"

BIN_OUT="$(mktemp /tmp/verify_con_leche.XXXXXX)"
trap 'rm -f "$BIN_OUT" "$SCRIPT_DIR/con_leche.cmi" "$SCRIPT_DIR/con_leche.cmo" "$SCRIPT_DIR/tests.cmi" "$SCRIPT_DIR/tests.cmo"' EXIT

echo "Compiling con_leche.ml and tests.ml against HOL Light kernel..."
ocamlc -w -a -I "$OCAMLLIB" -I "$OCAMLLIB/stublibs" -I "$OCAMLLIB/unix" -I "$ZARITH_DIR" -I "$HOLLIGHT_DIR" \
  -open Hol_loader -open Hol_fast \
  -pp "camlp5r -I $CAMLP5LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo" \
  -c "$SCRIPT_DIR/con_leche.ml"

ocamlc -w -a -I "$OCAMLLIB" -I "$OCAMLLIB/stublibs" -I "$OCAMLLIB/unix" -I "$ZARITH_DIR" -I "$HOLLIGHT_DIR" -I "$SCRIPT_DIR" \
  -open Hol_loader -open Hol_fast -open Con_leche \
  -pp "camlp5r -I $CAMLP5LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo" \
  -c "$SCRIPT_DIR/tests.ml"

ocamlc -w -a -I "$OCAMLLIB" -I "$OCAMLLIB/stublibs" -I "$OCAMLLIB/unix" -I "$ZARITH_DIR" -I "$HOLLIGHT_DIR" -I "$SCRIPT_DIR" \
  unix.cma zarith.cma "$HOLLIGHT_DIR/bignum.cmo" "$HOLLIGHT_DIR/hol_loader.cmo" "$HOLLIGHT_DIR/hol_core.cmo" "$HOLLIGHT_DIR/hol_fast.cmo" \
  "$SCRIPT_DIR/con_leche.cmo" "$SCRIPT_DIR/tests.cmo" \
  -o "$BIN_OUT"

echo "Executing HOL Light proof verification and executable test suite..."
ocamlrun -I "$OCAMLLIB/stublibs" "$BIN_OUT"
