#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PATH="/tmp/brew_env/bin:/opt/homebrew/bin:$PATH"
export OCAMLLIB="${OCAMLLIB:-/tmp/brew_env/opt/ocaml/lib/ocaml}"
export CAMLP5LIB="${CAMLP5LIB:-/tmp/brew_env/opt/camlp5/lib/ocaml/camlp5}"
export CAML_LD_LIBRARY_PATH="${CAML_LD_LIBRARY_PATH:-/tmp/brew_env/opt/ocaml/lib/ocaml/stublibs:/tmp/brew_env/lib/ocaml/stublibs:/tmp/brew_env/lib/ocaml/zarith}"
export HOLLIGHT_DIR="${HOLLIGHT_DIR:-$HOME/local/hol-light-master}"

BIN_OUT="$(mktemp /tmp/verify_con_leche.XXXXXX)"
trap 'rm -f "$BIN_OUT" "$SCRIPT_DIR/con_leche.cmi" "$SCRIPT_DIR/con_leche.cmo"' EXIT

echo "Compiling con_leche.ml against HOL Light kernel..."
ocamlc -I /tmp/brew_env/lib/ocaml/zarith -I "$HOLLIGHT_DIR" \
  -open Hol_loader -open Hol_fast \
  -pp "camlp5r pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo" \
  zarith.cma "$HOLLIGHT_DIR/bignum.cmo" "$HOLLIGHT_DIR/hol_loader.cmo" "$HOLLIGHT_DIR/hol_fast.cmo" \
  -o "$BIN_OUT" "$SCRIPT_DIR/con_leche.ml"

echo "Executing HOL Light proof verification..."
ocamlrun "$BIN_OUT"
