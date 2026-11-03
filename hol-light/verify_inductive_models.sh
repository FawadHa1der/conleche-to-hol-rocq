#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
: "${HOLLIGHT_DIR:?Set HOLLIGHT_DIR to a bootstrapped HOL Light source directory}"
BUILD="$(mktemp -d "${TMPDIR:-/tmp}/conleche-inductive.XXXXXX")"
trap 'rm -rf "$BUILD"' EXIT
OCAML_LIB="$(ocamlc -where)"
CAMLP5_LIB="$(camlp5 -where)"
ZARITH_LIB="$(ocamlfind query zarith)"
PP="camlp5r -I $CAMLP5_LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo"
FOUNDATION_OBJECTS=()
opens=(-open Hol_loader -open Hol_fast)
for module in Set_theory_core Set_theory_universe Set_theory_types Set_theory_omega Set_model_ops Set_theory_quotient Set_model_nat Set_theory_family ${INDUCTIVE_EXTRA_MODULES:-}; do
  source_base="$(printf '%s' "$module" | tr '[:upper:]' '[:lower:]')"
  cp "$ROOT/hol-light/$source_base.ml" "$BUILD/$source_base.ml"
  ocamlc -g -w -a -I "$OCAML_LIB/unix" -I "$ZARITH_LIB" -I "$HOLLIGHT_DIR" -I "$BUILD" "${opens[@]}" -pp "$PP" -c "$BUILD/$source_base.ml"
  FOUNDATION_OBJECTS+=("$BUILD/$source_base.cmo")
  opens+=(-open "$module")
done
ocamlc -g -w -a -I "$OCAML_LIB/unix" -I "$ZARITH_LIB" -I "$HOLLIGHT_DIR" unix.cma zarith.cma "$HOLLIGHT_DIR/bignum.cmo" "$HOLLIGHT_DIR/hol_loader.cmo" "$HOLLIGHT_DIR/hol_fast.cmo" "${FOUNDATION_OBJECTS[@]}" -o "$BUILD/verify-inductive"
OCAMLRUNPARAM=b ocamlrun -I "$ZARITH_LIB" "$BUILD/verify-inductive"
