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
source "$ROOT/hol-light/build_foundation.sh"
compile_foundation "$BUILD"
ocamlc -g -w -a -I "$OCAML_LIB/unix" -I "$ZARITH_LIB" -I "$HOLLIGHT_DIR" \
  unix.cma zarith.cma "$HOLLIGHT_DIR/bignum.cmo" \
  "$HOLLIGHT_DIR/hol_loader.cmo" "$HOLLIGHT_DIR/hol_fast.cmo" \
  "${FOUNDATION_OBJECTS[@]}" -o "$BUILD/verify-core"
OCAMLRUNPARAM=b ocamlrun -I "$ZARITH_LIB" "$BUILD/verify-core"
