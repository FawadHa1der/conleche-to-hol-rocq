#!/usr/bin/env bash
# Sourced by verification runners. Each invocation compiles current sources
# into the caller's fresh build directory; no shared module cache is used.
compile_foundation() {
  local build_dir="$1"
  local source_dir
  source_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
  local ocaml_lib camlp5_lib zarith_lib pp module source_base
  ocaml_lib="$(ocamlc -where)"
  camlp5_lib="$(camlp5 -where)"
  zarith_lib="$(ocamlfind query zarith)"
  pp="camlp5r -I $camlp5_lib pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo"
  local -a opens=(-open Hol_loader -open Hol_fast)
  FOUNDATION_OBJECTS=()
  for module in Set_theory_core Set_theory_universe Set_theory_types Set_theory_omega Set_model_ops Set_theory_quotient Set_model_nat Set_model_quot Set_model_eq Set_theory_family Set_theory_sigma Set_theory_tuple Set_model_graphrec Set_model_taggedsum Set_model_access Core_audit Checker_foundation Nat_install Zero_install Eq_install Quot_install; do
    source_base="$(printf '%s' "$module" | tr '[:upper:]' '[:lower:]')"
    cp "$source_dir/$source_base.ml" "$build_dir/$source_base.ml"
    ocamlc -g -w -a -I "$ocaml_lib/unix" -I "$zarith_lib" -I "$HOLLIGHT_DIR" -I "$build_dir" \
      "${opens[@]}" -pp "$pp" -c "$build_dir/$source_base.ml"
    FOUNDATION_OBJECTS+=("$build_dir/$source_base.cmo")
    opens+=(-open "$module")
  done
}
