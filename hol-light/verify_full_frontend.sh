#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
: "${HOLLIGHT_DIR:?Set HOLLIGHT_DIR to a bootstrapped HOL Light source directory}"
BUILD="$(mktemp -d "${TMPDIR:-/tmp}/conleche-full-frontend.XXXXXX")"
trap 'rm -rf "$BUILD"' EXIT
OCAML_LIB="$(ocamlc -where)"
CAMLP5_LIB="$(camlp5 -where)"
ZARITH_LIB="$(ocamlfind query zarith)"
PP="camlp5r -I $CAMLP5_LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo"
source "$ROOT/hol-light/build_foundation.sh"
compile_foundation "$BUILD"
opens=(-open Hol_loader -open Hol_fast)
objects=("${FOUNDATION_OBJECTS[@]}")
for module in Con_leche Scan Export_c Full_false; do
  source_base="$(printf '%s' "$module" | tr '[:upper:]' '[:lower:]')"
  cp "$ROOT/hol-light/$source_base.ml" "$BUILD/$source_base.ml"
  ocamlc -g -w -a -I "$OCAML_LIB/unix" -I "$ZARITH_LIB" -I "$HOLLIGHT_DIR" -I "$BUILD" "${opens[@]}" -pp "$PP" -c "$BUILD/$source_base.ml"
  objects+=("$BUILD/$source_base.cmo")
  opens+=(-open "$module")
done
ocamlc -g -w -a -I "$OCAML_LIB/unix" -I "$ZARITH_LIB" -I "$HOLLIGHT_DIR" unix.cma zarith.cma "$HOLLIGHT_DIR/bignum.cmo" "$HOLLIGHT_DIR/hol_loader.cmo" "$HOLLIGHT_DIR/hol_fast.cmo" "${objects[@]}" -o "$BUILD/verify-frontend"
OCAMLRUNPARAM=b ocamlrun -I "$ZARITH_LIB" "$BUILD/verify-frontend"
