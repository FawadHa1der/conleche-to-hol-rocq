#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
: "${HOLLIGHT_DIR:?Set HOLLIGHT_DIR to a bootstrapped HOL Light source directory}"
BUILD="$(mktemp -d "${TMPDIR:-/tmp}/conleche-core.XXXXXX")"
trap 'rm -rf "$BUILD"' EXIT
OCAML_LIB="$(ocamlc -where)"
CAMLP5_LIB="$(camlp5 -where)"
ZARITH_LIB="$(ocamlfind query zarith)"
PP="camlp5r -I $CAMLP5_LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo"
cp "$ROOT/hol-light/set_theory_core.ml" "$BUILD/set_theory_core.ml"
cp "$ROOT/hol-light/set_theory_universe.ml" "$BUILD/set_theory_universe.ml"
cp "$ROOT/hol-light/set_theory_types.ml" "$BUILD/set_theory_types.ml"
cp "$ROOT/hol-light/set_model_ops.ml" "$BUILD/set_model_ops.ml"
cp "$ROOT/hol-light/core_audit.ml" "$BUILD/core_audit.ml"
ocamlc -g -w -a -I "$OCAML_LIB/unix" -I "$ZARITH_LIB" -I "$HOLLIGHT_DIR" \
  -open Hol_loader -open Hol_fast -pp "$PP" -c "$BUILD/set_theory_core.ml"
ocamlc -g -w -a -I "$OCAML_LIB/unix" -I "$ZARITH_LIB" -I "$HOLLIGHT_DIR" -I "$BUILD" \
  -open Hol_loader -open Hol_fast -open Set_theory_core -pp "$PP" \
  -c "$BUILD/set_theory_universe.ml"
ocamlc -g -w -a -I "$OCAML_LIB/unix" -I "$ZARITH_LIB" -I "$HOLLIGHT_DIR" -I "$BUILD" \
  -open Hol_loader -open Hol_fast -open Set_theory_core -open Set_theory_universe -pp "$PP" \
  -c "$BUILD/set_theory_types.ml"
ocamlc -g -w -a -I "$OCAML_LIB/unix" -I "$ZARITH_LIB" -I "$HOLLIGHT_DIR" -I "$BUILD" \
  -open Hol_loader -open Hol_fast -open Set_theory_core -open Set_theory_universe \
  -open Set_theory_types -pp "$PP" -c "$BUILD/set_model_ops.ml"
ocamlc -g -w -a -I "$OCAML_LIB/unix" -I "$ZARITH_LIB" -I "$HOLLIGHT_DIR" -I "$BUILD" \
  -open Hol_loader -open Hol_fast -pp "$PP" -c "$BUILD/core_audit.ml"
ocamlc -g -w -a -I "$OCAML_LIB/unix" -I "$ZARITH_LIB" -I "$HOLLIGHT_DIR" \
  unix.cma zarith.cma "$HOLLIGHT_DIR/bignum.cmo" \
  "$HOLLIGHT_DIR/hol_loader.cmo" "$HOLLIGHT_DIR/hol_fast.cmo" \
  "$BUILD/set_theory_core.cmo" "$BUILD/set_theory_universe.cmo" \
  "$BUILD/set_theory_types.cmo" "$BUILD/set_model_ops.cmo" "$BUILD/core_audit.cmo" -o "$BUILD/verify-core"
OCAMLRUNPARAM=b ocamlrun -I "$ZARITH_LIB" "$BUILD/verify-core"
