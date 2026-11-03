#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

# Historical reproduction: use exactly the audited revision, not the repaired
# working tree. HOLLIGHT_DIR must already contain the bootstrapped HOL kernel.
: "${HOLLIGHT_DIR:?Set HOLLIGHT_DIR to the bootstrapped HOL Light directory}"
AUDITED_REVISION=aad90af9d4d0710759bdeb9bf1f989422a6bd036
BUILD="$(mktemp -d "${TMPDIR:-/tmp}/conleche-fidelity.XXXXXX")"
trap 'rm -rf "$BUILD"' EXIT
mkdir "$BUILD/rocq" "$BUILD/audit"
echo "Reproducing historical findings at $AUDITED_REVISION"
for module in SetTheory Syntax Denotes Semantics Kernel Frontend MainTheorem Tests; do
  git show "$AUDITED_REVISION:rocq/$module.v" > "$BUILD/rocq/$module.v"
  coqc -R "$BUILD/rocq" ConLeche "$BUILD/rocq/$module.v"
done
cp audit/RocqFidelity.v audit/UpstreamFixture.v "$BUILD/audit/"
coqc -R "$BUILD/rocq" ConLeche -R "$BUILD/audit" Audit "$BUILD/audit/RocqFidelity.v"
coqc -R "$BUILD/rocq" ConLeche -R "$BUILD/audit" Audit "$BUILD/audit/UpstreamFixture.v"
coqchk -silent -o -R "$BUILD/rocq" ConLeche -R "$BUILD/audit" Audit \
  Audit.RocqFidelity Audit.UpstreamFixture

OCAML_LIB="$(ocamlc -where)"
CAMLP5_LIB="$(camlp5 -where)"
ZARITH_LIB="$(ocamlfind query zarith)"
PP="camlp5r -I $CAMLP5_LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo"

# Compile the original source afresh, then extend it with the counterexample.
git show "$AUDITED_REVISION:hol-light/con_leche.ml" > "$BUILD/con_leche.ml"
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
