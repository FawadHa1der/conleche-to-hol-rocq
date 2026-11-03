#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

# First run rocq/verify.sh and hol-light/verify.sh to build their dependencies.
# HOLLIGHT_DIR must be the HOL Light tree bootstrapped by hol-light/verify.sh.
: "${HOLLIGHT_DIR:?Set HOLLIGHT_DIR to the bootstrapped HOL Light directory}"

coqc -R rocq ConLeche -R audit Audit audit/RocqFidelity.v
coqc -R rocq ConLeche -R audit Audit audit/UpstreamFixture.v
coqchk -silent -o -R rocq ConLeche -R audit Audit \
  Audit.RocqFidelity Audit.UpstreamFixture

BUILD="$(mktemp -d "${TMPDIR:-/tmp}/conleche-fidelity.XXXXXX")"
trap 'rm -rf "$BUILD"' EXIT
OCAML_LIB="$(ocamlc -where)"
CAMLP5_LIB="$(camlp5 -where)"
ZARITH_LIB="$(ocamlfind query zarith)"
PP="camlp5r -I $CAMLP5_LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo"

# Compile the original source afresh, avoiding the verification scripts'
# shared /tmp module cache. Then extend it with the counterexample proof.
cp hol-light/con_leche.ml "$BUILD/con_leche.ml"
cp audit/hol_set_theory_counterexample.ml "$BUILD/hol_set_theory_counterexample.ml"
ocamlc -w -a -I "$OCAML_LIB/unix" -I "$ZARITH_LIB" -I "$HOLLIGHT_DIR" \
  -open Hol_loader -open Hol_fast -pp "$PP" -c "$BUILD/con_leche.ml"
ocamlc -w -a -I "$OCAML_LIB/unix" -I "$ZARITH_LIB" -I "$HOLLIGHT_DIR" -I "$BUILD" \
  -open Hol_loader -open Hol_fast -open Con_leche -pp "$PP" \
  -c "$BUILD/hol_set_theory_counterexample.ml"
ocamlc -w -a -I "$OCAML_LIB/unix" -I "$ZARITH_LIB" -I "$HOLLIGHT_DIR" -I "$BUILD" \
  unix.cma zarith.cma "$HOLLIGHT_DIR/bignum.cmo" \
  "$HOLLIGHT_DIR/hol_loader.cmo" "$HOLLIGHT_DIR/hol_fast.cmo" \
  "$BUILD/con_leche.cmo" "$BUILD/hol_set_theory_counterexample.cmo" \
  -o "$BUILD/verify-findings"
ocamlrun -I "$ZARITH_LIB" "$BUILD/verify-findings"
