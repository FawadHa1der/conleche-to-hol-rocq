#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
: "${HOLLIGHT_DIR:?Set HOLLIGHT_DIR to the bootstrapped HOL Light source directory}"
BUILD="$(mktemp -d "${TMPDIR:-/tmp}/conleche-scan.XXXXXX")"
trap 'rm -rf "$BUILD"' EXIT
OCAML_LIB="$(ocamlc -where)"
CAMLP5_LIB="$(camlp5 -where)"
ZARITH_LIB="$(ocamlfind query zarith)"
PP="camlp5r -I $CAMLP5_LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo"
cp "$ROOT/hol-light/scan.ml" "$BUILD/scan.ml"
ocamlc -g -w -a -I "$OCAML_LIB/unix" -I "$ZARITH_LIB" -I "$HOLLIGHT_DIR" -I "$BUILD" -open Hol_loader -open Hol_fast -pp "$PP" -c "$BUILD/scan.ml"
sed '/^needs "pair.ml";;/d' "$HOLLIGHT_DIR/compute.ml" > "$BUILD/compute_runtime.ml"
ocamlc -g -w -a -I "$OCAML_LIB/unix" -I "$ZARITH_LIB" -I "$HOLLIGHT_DIR" -I "$BUILD" -open Hol_loader -open Hol_fast -pp "$PP" -c "$BUILD/compute_runtime.ml"
cp "$ROOT/hol-light/scan_tests.ml" "$BUILD/scan_tests.ml"
ocamlc -g -w -a -I "$OCAML_LIB/unix" -I "$ZARITH_LIB" -I "$HOLLIGHT_DIR" -I "$BUILD" -open Hol_loader -open Hol_fast -open Scan -open Compute_runtime -pp "$PP" -c "$BUILD/scan_tests.ml"
ocamlc -g -w -a -I "$OCAML_LIB/unix" -I "$ZARITH_LIB" -I "$HOLLIGHT_DIR" unix.cma zarith.cma "$HOLLIGHT_DIR/bignum.cmo" "$HOLLIGHT_DIR/hol_loader.cmo" "$HOLLIGHT_DIR/hol_fast.cmo" "$BUILD/scan.cmo" "$BUILD/compute_runtime.cmo" "$BUILD/scan_tests.cmo" -o "$BUILD/verify-scan"
OCAMLRUNPARAM=b ocamlrun -I "$ZARITH_LIB" "$BUILD/verify-scan"
