#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
python3 "$SCRIPT_DIR/../verification/emit_hol_prelude.py" --check

# ---------------------------------------------------------------------------
# 1. Toolchain Discovery (opam / system PATH first, local brew_env fallback)
# ---------------------------------------------------------------------------
LOCAL_PREFIX="$HOME/local"
if [ ! -d "$LOCAL_PREFIX/hol-light-master" ] && [ -d "$HOME/.gemini/users/user1/local/hol-light-master" ]; then
  LOCAL_PREFIX="$HOME/.gemini/users/user1/local"
fi
BREW_ENV="/tmp/brew_env"
if [ ! -d "$BREW_ENV" ] && [ -d "$LOCAL_PREFIX/brew_prefix" ]; then
  BREW_ENV="$LOCAL_PREFIX/brew_prefix"
fi

if ! command -v ocamlc >/dev/null 2>&1 || ! command -v camlp5r >/dev/null 2>&1; then
  if command -v opam >/dev/null 2>&1 && opam env >/dev/null 2>&1; then
    eval "$(opam env)"
  fi
fi

if [ -d "$BREW_ENV/bin" ]; then
  export PATH="$BREW_ENV/bin:/opt/homebrew/bin:$PATH"
fi

if ! command -v ocamlc >/dev/null 2>&1 || ! command -v camlp5r >/dev/null 2>&1; then
  echo "ERROR: 'ocamlc' and/or 'camlp5r' not found on PATH." >&2
  echo "Install OCaml, camlp5, and zarith via opam:" >&2
  echo "  opam install ocaml camlp5 zarith camlp-streams" >&2
  exit 1
fi

if [ -z "${OCAMLLIB:-}" ]; then
  if [ -d "$BREW_ENV/opt/ocaml/lib/ocaml" ]; then
    export OCAMLLIB="$BREW_ENV/opt/ocaml/lib/ocaml"
  else
    export OCAMLLIB="$(ocamlc -where)"
  fi
fi

if [ -z "${CAMLP5LIB:-}" ]; then
  if [ -d "$BREW_ENV/opt/camlp5/lib/ocaml/camlp5" ]; then
    export CAMLP5LIB="$BREW_ENV/opt/camlp5/lib/ocaml/camlp5"
  else
    export CAMLP5LIB="$(camlp5 -where)"
  fi
fi

ZARITH_DIR=""
if [ -d "$BREW_ENV/lib/ocaml/zarith" ]; then
  ZARITH_DIR="$BREW_ENV/lib/ocaml/zarith"
elif command -v ocamlfind >/dev/null 2>&1 && ocamlfind query zarith >/dev/null 2>&1; then
  ZARITH_DIR="$(ocamlfind query zarith)"
elif [ -d "$OCAMLLIB/zarith" ]; then
  ZARITH_DIR="$OCAMLLIB/zarith"
elif [ -d "$OCAMLLIB/../zarith" ]; then
  ZARITH_DIR="$(cd "$OCAMLLIB/../zarith" && pwd)"
else
  echo "ERROR: Could not locate 'zarith' library directory." >&2
  echo "Install zarith via: opam install zarith" >&2
  exit 1
fi

STREAMS_DIR=""
if [ -d "$BREW_ENV/lib/ocaml/camlp-streams" ]; then
  STREAMS_DIR="$BREW_ENV/lib/ocaml/camlp-streams"
elif [ -d "$BREW_ENV/lib/ocaml/site-lib/camlp-streams" ]; then
  STREAMS_DIR="$BREW_ENV/lib/ocaml/site-lib/camlp-streams"
elif command -v ocamlfind >/dev/null 2>&1 && ocamlfind query camlp-streams >/dev/null 2>&1; then
  STREAMS_DIR="$(ocamlfind query camlp-streams)"
elif [ -d "$OCAMLLIB/camlp-streams" ]; then
  STREAMS_DIR="$OCAMLLIB/camlp-streams"
elif [ -d "$OCAMLLIB/../camlp-streams" ]; then
  STREAMS_DIR="$(cd "$OCAMLLIB/../camlp-streams" && pwd)"
fi

export CAML_LD_LIBRARY_PATH="${CAML_LD_LIBRARY_PATH:-$OCAMLLIB/stublibs:$ZARITH_DIR${BREW_ENV:+:$BREW_ENV/lib/ocaml/stublibs}${LOCAL_PREFIX:+:$LOCAL_PREFIX/cellar/ocaml/5.5.2/lib/ocaml/stublibs}}"

# ---------------------------------------------------------------------------
# 2. Locate or Clone HOL Light (HOLLIGHT_DIR)
# ---------------------------------------------------------------------------
if [ -z "${HOLLIGHT_DIR:-}" ]; then
  for candidate in \
    "$SCRIPT_DIR/hol-light" \
    "$SCRIPT_DIR/../hol-light" \
    "$HOME/hol-light" \
    "$LOCAL_PREFIX/hol-light-master" \
    "$HOME/.gemini/users/user1/local/hol-light-master" \
    "$SCRIPT_DIR/.hol-light-cache"; do
    if [ -d "$candidate" ] && [ -f "$candidate/fusion.ml" ]; then
      HOLLIGHT_DIR="$(cd "$candidate" && pwd)"
      break
    fi
  done
fi

if [ -z "${HOLLIGHT_DIR:-}" ] || [ ! -f "$HOLLIGHT_DIR/fusion.ml" ]; then
  HOLLIGHT_DIR="$SCRIPT_DIR/.hol-light-cache"
  echo "HOLLIGHT_DIR not set; cloning https://github.com/jrh13/hol-light.git into $HOLLIGHT_DIR..."
  git clone --depth 1 https://github.com/jrh13/hol-light.git "$HOLLIGHT_DIR"
fi
export HOLLIGHT_DIR

# ---------------------------------------------------------------------------
# 3. Self-Bootstrap HOL Light Kernel Modules if Missing on a Fresh Clone
#    (pa_j.cmo, bignum.cmo, hol_loader.cmo, hol_fast.cmo)
# ---------------------------------------------------------------------------
bootstrap_hol_light() {
  echo "Bootstrapping HOL Light kernel modules in $HOLLIGHT_DIR (one-time setup)..."
  (
    cd "$HOLLIGHT_DIR"
    if [ ! -f "pa_j.cmo" ]; then
      echo "  [1/4] Building Camlp5 quotation syntax extension (pa_j.cmo)..."
      if [ ! -f "pa_j.ml" ]; then
        cp "pa_j/$(pa_j/chooser.sh)" pa_j.ml
      fi
      ocamlc -g -w -a -safe-string -c \
        -pp "camlp5r -I $CAMLP5LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo" \
        -I "$OCAMLLIB" -I "$CAMLP5LIB" -I "${STREAMS_DIR:-$OCAMLLIB}" pa_j.ml
    fi

    if [ ! -f "bignum.cmo" ]; then
      echo "  [2/4] Building arbitrary-precision arithmetic wrapper (bignum.cmo)..."
      ocamlc -g -w -a -I "$OCAMLLIB" -I "$ZARITH_DIR" -c -o bignum.cmo bignum_zarith.ml
    fi

    if [ ! -f "hol_loader.cmo" ]; then
      echo "  [3/4] Building HOL Light file loader (hol_loader.cmo)..."
      ocamlc -g -w -a -I "$OCAMLLIB" -c hol_loader.ml -o hol_loader.cmo
    fi

    if [ ! -f "hol_fast.cmo" ]; then
      echo "  [4/4] Inlining and compiling HOL Light kernel & core theories (hol_fast.cmo)..."
      cat << 'EOF' > hol_fast_src.ml
include Bignum;;
open Hol_loader;;
let float_sqrt = sqrt;;
let float_fabs = abs_float;;
loads "system.ml";;
loads "lib.ml";;
loads "fusion.ml";;
loads "basics.ml";;
loads "nets.ml";;
loads "printer.ml";;
loads "preterm.ml";;
loads "parser.ml";;
loads "equal.ml";;
loads "bool.ml";;
loads "drule.ml";;
loads "tactics.ml";;
loads "itab.ml";;
loads "simp.ml";;
loads "theorems.ml";;
loads "ind_defs.ml";;
loads "class.ml";;
loads "trivia.ml";;
loads "canon.ml";;
loads "meson.ml";;
loads "quot.ml";;
loads "impconv.ml";;
loads "pair.ml";;
loads "nums.ml";;
loads "recursion.ml";;
loads "arith.ml";;
loads "wf.ml";;
loads "calc_num.ml";;
loads "ind_types.ml";;
loads "lists.ml";;
EOF
      HOLLIGHT_DIR="$HOLLIGHT_DIR" ocaml -I "$OCAMLLIB" inline_load.ml hol_fast_src.ml hol_fast_inlined.ml -omit-prelude
      ocamlc -g -w -a -I "$OCAMLLIB" -I "$OCAMLLIB/unix" -I "$ZARITH_DIR" -I "$HOLLIGHT_DIR" \
        -pp "camlp5r -I $CAMLP5LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo" \
        -c hol_loader.cmo bignum.cmo hol_fast_inlined.ml -o hol_fast.cmo
    fi
  )
}

if [ ! -f "$HOLLIGHT_DIR/pa_j.cmo" ] || \
   [ ! -f "$HOLLIGHT_DIR/bignum.cmo" ] || \
   [ ! -f "$HOLLIGHT_DIR/hol_loader.cmo" ] || \
   [ ! -f "$HOLLIGHT_DIR/hol_fast.cmo" ]; then
  bootstrap_hol_light
fi

# ---------------------------------------------------------------------------
# 4. Compile & Execute con_leche.ml and tests.ml Against HOL Light Kernel
# ---------------------------------------------------------------------------
BUILD_DIR="$(mktemp -d "${TMPDIR:-/tmp}/verify-con-leche.XXXXXX")"
BIN_OUT="$BUILD_DIR/verify"
cleanup_build() {
  if [ "${HOL_KEEP_BUILD:-0}" = 1 ]; then
    echo "Retained HOL replay build: $BUILD_DIR"
  else
    rm -rf "$BUILD_DIR"
  fi
}
trap cleanup_build EXIT
cp "$SCRIPT_DIR/verify.sh" "$BUILD_DIR/verify.sh.snapshot"
cp "$SCRIPT_DIR/../verification/emit_hol_prelude.py" "$BUILD_DIR/emit_hol_prelude.py.snapshot"
cp "$SCRIPT_DIR/con_leche.ml" "$SCRIPT_DIR/tests.ml" "$SCRIPT_DIR/scan.ml" \
   "$SCRIPT_DIR/export_c.ml" "$SCRIPT_DIR/full_false.ml" "$SCRIPT_DIR/scan_tests.ml" \
   "$SCRIPT_DIR/spine_model.ml" "$SCRIPT_DIR/nat_iota.ml" "$SCRIPT_DIR/recursor_transfer.ml" \
   "$SCRIPT_DIR/plain_rule.ml" "$SCRIPT_DIR/nat_plain_rules.ml" "$SCRIPT_DIR/graded_context.ml" "$SCRIPT_DIR/graded_kernel.ml" \
   "$SCRIPT_DIR/graded_eta.ml" "$SCRIPT_DIR/source_judgments.ml" \
   "$SCRIPT_DIR/level_compare.ml" "$SCRIPT_DIR/source_universes.ml" "$SCRIPT_DIR/level_compare_tests.ml" \
   "$SCRIPT_DIR/io_grade.ml" "$SCRIPT_DIR/source_syntax.ml" "$SCRIPT_DIR/source_context.ml" "$SCRIPT_DIR/source_claims.ml" "$SCRIPT_DIR/source_frame.ml" "$SCRIPT_DIR/source_io.ml" "$SCRIPT_DIR/source_io_app.ml" "$SCRIPT_DIR/source_io_let.ml" "$SCRIPT_DIR/source_parameters.ml" "$SCRIPT_DIR/source_constants.ml" "$SCRIPT_DIR/source_literals.ml" "$SCRIPT_DIR/source_list_inst.ml" "$SCRIPT_DIR/source_inference.ml" "$SCRIPT_DIR/source_literal_sound.ml" "$SCRIPT_DIR/source_full.ml" "$SCRIPT_DIR/source_reduction.ml" "$SCRIPT_DIR/source_io_pi.ml" "$SCRIPT_DIR/source_delta.ml" "$SCRIPT_DIR/source_literal_ops.ml" "$SCRIPT_DIR/source_defeq.ml" "$SCRIPT_DIR/source_lambda.ml" "$SCRIPT_DIR/source_binder.ml" "$SCRIPT_DIR/source_quick.ml" "$SCRIPT_DIR/source_eta.ml" "$SCRIPT_DIR/source_prop_point.ml" "$SCRIPT_DIR/source_proof_irrel.ml" "$SCRIPT_DIR/source_projection.ml" "$SCRIPT_DIR/level_zeroness.ml" "$SCRIPT_DIR/source_prop_execution.ml" "$SCRIPT_DIR/source_iota.ml" "$SCRIPT_DIR/source_iota_certificates.ml" "$SCRIPT_DIR/source_iota_nat.ml" "$SCRIPT_DIR/source_nat_reduction.ml" "$SCRIPT_DIR/source_major.ml" "$SCRIPT_DIR/source_nat_execution.ml" "$SCRIPT_DIR/source_iota_facts.ml" "$SCRIPT_DIR/source_major_sound.ml" "$SCRIPT_DIR/source_quot_execution.ml" "$SCRIPT_DIR/source_telescope.ml" "$SCRIPT_DIR/source_iota_fit.ml" "$SCRIPT_DIR/source_quot_reduction.ml" "$SCRIPT_DIR/quot_rule_values.ml" "$SCRIPT_DIR/quot_spine_values.ml" "$SCRIPT_DIR/quot_rule_graded.ml" "$SCRIPT_DIR/quot_lift_reduction.ml" "$SCRIPT_DIR/source_quot_certificates.ml" "$SCRIPT_DIR/source_quot_fire.ml" "$SCRIPT_DIR/source_quot_lift.ml" "$SCRIPT_DIR/source_whnf_core.ml" "$SCRIPT_DIR/source_whnf_core_sound.ml" "$SCRIPT_DIR/source_nat_arithmetic.ml" "$SCRIPT_DIR/source_native.ml" "$SCRIPT_DIR/source_whnf_loop.ml" "$SCRIPT_DIR/source_whnf_loop_sound.ml" "$SCRIPT_DIR/source_prop_read.ml" "$SCRIPT_DIR/source_certificates.ml" "$SCRIPT_DIR/source_defeq_body.ml" "$SCRIPT_DIR/source_knot.ml" "$SCRIPT_DIR/source_knot_shapes.ml" "$SCRIPT_DIR/source_knot_prop.ml" "$SCRIPT_DIR/source_infer_full_sound.ml" "$SCRIPT_DIR/source_infer_io_sound.ml" "$SCRIPT_DIR/source_certificate_sound.ml" "$SCRIPT_DIR/source_delta_sound.ml" "$SCRIPT_DIR/source_lazy_step_sound.ml" "$SCRIPT_DIR/source_lazy_loop_sound.ml" "$SCRIPT_DIR/source_lazy_projection_sound.ml" "$SCRIPT_DIR/source_compare_sound.ml" "$SCRIPT_DIR/source_equality_sound.ml" "$SCRIPT_DIR/source_stuck_cases.ml" "$SCRIPT_DIR/source_stuck_sound.ml" "$SCRIPT_DIR/source_offset_sound.ml" "$SCRIPT_DIR/source_argument.ml" "$SCRIPT_DIR/source_equality_execution.ml" "$SCRIPT_DIR/source_native_values.ml" "$SCRIPT_DIR/source_native_sound.ml" "$SCRIPT_DIR/source_native_execution.ml" "$SCRIPT_DIR/source_semantic_services.ml" "$SCRIPT_DIR/source_knot_sound.ml" "$SCRIPT_DIR/source_prop_inst.ml" "$SCRIPT_DIR/source_prop_wrappers.ml" "$SCRIPT_DIR/source_identity_syntax.ml" "$SCRIPT_DIR/source_identity_reduction.ml" "$SCRIPT_DIR/source_identity_unwrap.ml" "$SCRIPT_DIR/source_prop_levels.ml" "$SCRIPT_DIR/source_type_former.ml" "$SCRIPT_DIR/source_type_application.ml" "$SCRIPT_DIR/source_prop_opening.ml" "$SCRIPT_DIR/source_prop_binder.ml" "$SCRIPT_DIR/source_type_head.ml" "$SCRIPT_DIR/source_type_sort.ml" "$SCRIPT_DIR/source_level_support.ml" "$SCRIPT_DIR/source_fast_head.ml" "$SCRIPT_DIR/source_fast_point.ml" "$SCRIPT_DIR/source_declaration_checks.ml" "$SCRIPT_DIR/source_declaration_semantics.ml" "$SCRIPT_DIR/source_value_install.ml" "$SCRIPT_DIR/source_value_scope.ml" "$SCRIPT_DIR/source_basis_syntax.ml" "$SCRIPT_DIR/source_canon.ml" "$SCRIPT_DIR/source_canon_info.ml" "$SCRIPT_DIR/source_pins.ml" "$SCRIPT_DIR/source_basis_stage.ml" "$SCRIPT_DIR/source_basis_scope.ml" "$SCRIPT_DIR/source_basis_grading.ml" "$SCRIPT_DIR/source_zero_grading.ml" "$SCRIPT_DIR/source_nat_grading.ml" "$SCRIPT_DIR/source_eq_signatures.ml" "$SCRIPT_DIR/source_eq_recursor.ml" "$SCRIPT_DIR/source_eq_grading.ml" "$SCRIPT_DIR/source_quot_signatures.ml" "$SCRIPT_DIR/source_quot_lift_signature.ml" "$SCRIPT_DIR/source_quot_ind_signature.ml" "$SCRIPT_DIR/source_quot_sound_signature.ml" "$SCRIPT_DIR/source_quot_grading.ml" "$SCRIPT_DIR/source_basis_model.ml" "$SCRIPT_DIR/source_quotient_stage.ml" "$SCRIPT_DIR/source_and_pin.ml" "$SCRIPT_DIR/source_axiom_pins.ml" "$SCRIPT_DIR/source_trust_pins.ml" "$SCRIPT_DIR/source_trust_stage.ml" "$SCRIPT_DIR/source_axiom_install.ml" "$SCRIPT_DIR/source_trust_compiler_model.ml" "$SCRIPT_DIR/source_logic_values.ml" "$SCRIPT_DIR/source_propext_values.ml" "$SCRIPT_DIR/source_choice_values.ml" "$SCRIPT_DIR/source_axiom_readings.ml" "$SCRIPT_DIR/source_axiom_members.ml" "$SCRIPT_DIR/source_standard_axiom_model.ml" "$SCRIPT_DIR/source_identity_certificate.ml" "$SCRIPT_DIR/source_reduce_certificate.ml" "$SCRIPT_DIR/source_of_reduce_model.ml" "$SCRIPT_DIR/source_axiom_stage.ml" "$SCRIPT_DIR/source_axiom_model.ml" "$SCRIPT_DIR/source_reduce_retained.ml" "$SCRIPT_DIR/source_reduce_persistence.ml" "$SCRIPT_DIR/source_axiom_persistence.ml" "$SCRIPT_DIR/source_nat_pins.ml" "$SCRIPT_DIR/source_nat_equations.ml" "$SCRIPT_DIR/source_nat_structural.ml" "$SCRIPT_DIR/source_nat_context.ml" "$SCRIPT_DIR/source_nat_fragment.ml" "$SCRIPT_DIR/source_nat_signatures.ml" "$SCRIPT_DIR/source_nat_substitution.ml" "$SCRIPT_DIR/source_nat_reading.ml" "$SCRIPT_DIR/source_nat_reading_grade.ml" "$SCRIPT_DIR/source_nat_term_typing.ml" "$SCRIPT_DIR/source_nat_equation_typing.ml" "$SCRIPT_DIR/source_nat_install_facts.ml" "$SCRIPT_DIR/source_nat_install_context.ml" "$SCRIPT_DIR/source_nat_installed_equation.ml" "$SCRIPT_DIR/source_nat_certificate_install.ml" "$SCRIPT_DIR/source_nat_growth.ml" "$SCRIPT_DIR/source_nat_invariant.ml" "$SCRIPT_DIR/source_nat_certified_install.ml" "$SCRIPT_DIR/source_nat_recurrence.ml" "$SCRIPT_DIR/source_nat_ground_context.ml" "$SCRIPT_DIR/source_nat_equation_laws.ml" "$SCRIPT_DIR/source_nat_ground_result.ml" "$SCRIPT_DIR/source_nat_retained.ml" "$SCRIPT_DIR/source_nat_wf_pins.ml" "$SCRIPT_DIR/source_nat_wf_statements.ml" "$SCRIPT_DIR/source_nat_wf_checks.ml" "$SCRIPT_DIR/source_nat_wf_runs.ml" "$SCRIPT_DIR/source_nat_definition_stage.ml" "$SCRIPT_DIR/source_checked_term.ml" "$SCRIPT_DIR/source_nat_wf_claims.ml" "$SCRIPT_DIR/source_nat_wf_fragment.ml" "$SCRIPT_DIR/source_nat_wf_context.ml" "$SCRIPT_DIR/source_nat_wf_reading.ml" "$SCRIPT_DIR/source_nat_wf_reading_grade.ml" "$SCRIPT_DIR/source_nat_wf_eq_typing.ml" "$SCRIPT_DIR/source_nat_wf_statement_typing.ml" "$SCRIPT_DIR/source_nat_wf_equality.ml" "$SCRIPT_DIR/source_nat_wf_applied.ml" "$SCRIPT_DIR/source_nat_wf_transport.ml" "$SCRIPT_DIR/source_nat_wf_realize.ml" "$SCRIPT_DIR/source_nat_wf_installation.ml" "$SCRIPT_DIR/source_nat_wf_clauses.ml" "$SCRIPT_DIR/source_nat_wf_install_facts.ml" "$SCRIPT_DIR/source_nat_wf_holds.ml" "$SCRIPT_DIR/source_nat_wf_accepted.ml" "$SCRIPT_DIR/source_nat_wf_invariant.ml" "$SCRIPT_DIR/source_nat_wf_certified_install.ml" "$SCRIPT_DIR/source_nat_wf_retained.ml" "$SCRIPT_DIR/source_nat_wf_operand_typing.ml" "$SCRIPT_DIR/source_nat_wf_value_clauses.ml" "$SCRIPT_DIR/source_nat_wf_ground_context.ml" "$SCRIPT_DIR/source_nat_wf_arithmetic.ml" "$SCRIPT_DIR/source_nat_wf_structural_values.ml" "$SCRIPT_DIR/source_nat_wf_divmod_clauses.ml" "$SCRIPT_DIR/source_nat_wf_divmod.ml" "$SCRIPT_DIR/source_nat_wf_gcd.ml" "$SCRIPT_DIR/source_nat_wf_shift.ml" "$SCRIPT_DIR/source_nat_bit_recurrence.ml" "$SCRIPT_DIR/source_nat_wf_bits.ml" "$SCRIPT_DIR/source_nat_native_result.ml" "$SCRIPT_DIR/source_nat_native_services.ml" "$SCRIPT_DIR/source_native_certified_knot.ml" "$SCRIPT_DIR/source_block_shape.ml" "$SCRIPT_DIR/source_block_parts.ml" "$SCRIPT_DIR/source_inductive_stage.ml" "$SCRIPT_DIR/source_check_decl.ml" "$SCRIPT_DIR/source_basis_native.ml" "$SCRIPT_DIR/source_decl_native.ml" "$SCRIPT_DIR/source_basis_reduce.ml" "$SCRIPT_DIR/source_block_metadata.ml" "$SCRIPT_DIR/source_block_telescope.ml" "$SCRIPT_DIR/source_block_formers.ml" "$SCRIPT_DIR/source_block_constructors.ml" "$SCRIPT_DIR/source_nest_records.ml" "$SCRIPT_DIR/source_nest_syntax.ml" "$SCRIPT_DIR/source_nest_context.ml" "$SCRIPT_DIR/source_nest_fields.ml" "$SCRIPT_DIR/source_nest_frames.ml" "$SCRIPT_DIR/source_nest_walk.ml" "$SCRIPT_DIR/source_nest_root.ml" "$SCRIPT_DIR/source_class_read.ml" "$SCRIPT_DIR/source_class_records.ml" "$SCRIPT_DIR/source_class_generate.ml" "$SCRIPT_DIR/source_target_params.ml" "$SCRIPT_DIR/source_target_major.ml" "$SCRIPT_DIR/source_class_fields.ml" "$SCRIPT_DIR/source_class_targets.ml" "$SCRIPT_DIR/source_rec_names.ml" "$SCRIPT_DIR/source_rec_typecheck.ml" "$SCRIPT_DIR/source_rec_rulecheck.ml" "$SCRIPT_DIR/source_rec_stage.ml" "$SCRIPT_DIR/source_rec_store.ml" "$SCRIPT_DIR/source_table_records.ml" "$SCRIPT_DIR/source_table_flatten.ml" "$SCRIPT_DIR/source_projection_syntax.ml" "$SCRIPT_DIR/source_projection_install.ml" "$SCRIPT_DIR/source_block_pass_records.ml" "$SCRIPT_DIR/source_block_pass.ml" "$SCRIPT_DIR/source_block_tail.ml" "$SCRIPT_DIR/source_table_invariant.ml" "$SCRIPT_DIR/source_full_dispatch.ml" "$SCRIPT_DIR/source_block_table_invariant.ml" "$SCRIPT_DIR/source_block_retention.ml" "$SCRIPT_DIR/source_result_geometry.ml" "$SCRIPT_DIR/source_full_invariant.ml" "$SCRIPT_DIR/source_full_models.ml" "$SCRIPT_DIR/source_prepare_front.ml" "$SCRIPT_DIR/source_front_shape.ml" "$SCRIPT_DIR/source_used_constants.ml" "$SCRIPT_DIR/source_hoist_index.ml" "$SCRIPT_DIR/source_hoist_degree.ml" "$SCRIPT_DIR/source_hoist_walk.ml" "$SCRIPT_DIR/source_hoist_measure.ml" "$SCRIPT_DIR/source_hoist_adequacy.ml" "$SCRIPT_DIR/source_hoist_targets.ml" "$SCRIPT_DIR/source_hoist_keys.ml" "$SCRIPT_DIR/source_sort_merge.ml" "$SCRIPT_DIR/source_sort_split.ml" "$SCRIPT_DIR/source_sort_unique.ml" "$SCRIPT_DIR/source_sort_shape.ml" "$SCRIPT_DIR/source_hoist_sort.ml" "$SCRIPT_DIR/source_front_size.ml" "$SCRIPT_DIR/source_preparation.ml" "$SCRIPT_DIR/source_eq_execution.ml" "$SCRIPT_DIR/eq_rule_values.ml" "$SCRIPT_DIR/eq_spine_values.ml" "$SCRIPT_DIR/eq_rule_graded.ml" "$SCRIPT_DIR/eq_iota_reduction.ml" "$SCRIPT_DIR/source_eq_reduction.ml" "$SCRIPT_DIR/source_empty_knot.ml" "$SCRIPT_DIR/source_prelude_bytes.ml" "$SCRIPT_DIR/source_byte_pipeline.ml" "$SCRIPT_DIR/source_byte_scope.ml" "$SCRIPT_DIR/source_major_noneta.ml" "$SCRIPT_DIR/source_nat_prepared.ml" "$SCRIPT_DIR/source_argument_point.ml" "$SCRIPT_DIR/source_nat_major.ml" "$SCRIPT_DIR/source_nat_ctor_levels.ml" "$SCRIPT_DIR/source_nat_knot_reduction.ml" "$SCRIPT_DIR/source_nat_dispatch.ml" "$SCRIPT_DIR/source_certified_spine.ml" "$SCRIPT_DIR/source_quot_prepared_fire.ml" "$SCRIPT_DIR/source_quot_certificate_spine.ml" "$SCRIPT_DIR/source_quot_prepared_value.ml" "$SCRIPT_DIR/source_quot_prepared_execution.ml" "$SCRIPT_DIR/source_argument_certified.ml" "$SCRIPT_DIR/source_quot_major.ml" "$SCRIPT_DIR/source_quot_any_levels.ml" "$SCRIPT_DIR/source_quot_knot_reduction.ml" "$SCRIPT_DIR/source_quot_ind_prepared_execution.ml" "$SCRIPT_DIR/source_quot_ind_knot_reduction.ml" "$SCRIPT_DIR/source_rec_dispatch.ml" "$SCRIPT_DIR/source_eq_dispatch.ml" "$SCRIPT_DIR/source_quot_dispatch.ml" "$SCRIPT_DIR/source_bulk_syntax.ml" "$SCRIPT_DIR/source_bulk_reading.ml" "$SCRIPT_DIR/source_bulk_grading.ml" "$SCRIPT_DIR/source_bulk_prefix.ml" "$SCRIPT_DIR/source_projection_run.ml" "$SCRIPT_DIR/source_projection_frames.ml" "$SCRIPT_DIR/source_projection_reading.ml" "$SCRIPT_DIR/source_projection_types.ml" "$SCRIPT_DIR/source_projection_typed.ml" "$SCRIPT_DIR/source_projection_inference.ml" "$SCRIPT_DIR/source_projection_services.ml" "$SCRIPT_DIR/source_projection_fields.ml" "$SCRIPT_DIR/source_projection_selected.ml" "$SCRIPT_DIR/source_projection_reduction.ml" "$SCRIPT_DIR/source_projection_recursive.ml" "$SCRIPT_DIR/source_projection_persistence.ml" "$SCRIPT_DIR/source_table_scope.ml" "$SCRIPT_DIR/source_full_scope.ml" "$SCRIPT_DIR/source_table_names.ml" "$SCRIPT_DIR/source_table_ctor_presence.ml" "$SCRIPT_DIR/source_table_ctor_retention.ml" "$SCRIPT_DIR/source_full_table_names.ml" "$SCRIPT_DIR/source_unit_execution.ml" "$SCRIPT_DIR/source_io_normal_member.ml" "$SCRIPT_DIR/source_unit_types.ml" "$SCRIPT_DIR/source_unit_certificate.ml" "$SCRIPT_DIR/source_unit_knot.ml" "$SCRIPT_DIR/source_unit_persistence.ml" "$SCRIPT_DIR/source_comparison_values.ml" "$SCRIPT_DIR/source_structure_eta_execution.ml" "$SCRIPT_DIR/source_eta_values.ml" "$SCRIPT_DIR/source_structure_eta_values.ml" "$SCRIPT_DIR/source_structure_eta_certificate.ml" "$SCRIPT_DIR/source_structure_knot.ml" "$SCRIPT_DIR/source_eta_persistence.ml" "$SCRIPT_DIR/source_structure_transfer.ml" "$SCRIPT_DIR/source_basis_structure.ml" "$SCRIPT_DIR/source_basis_heads.ml" "$SCRIPT_DIR/source_basis_projection.ml" "$SCRIPT_DIR/source_structure_services.ml" "$SCRIPT_DIR/source_structure_invariant.ml" "$SCRIPT_DIR/source_structure_declarations.ml" "$SCRIPT_DIR/source_builtin_recursors.ml" "$SCRIPT_DIR/source_builtin_transfer.ml" "$SCRIPT_DIR/source_basis_interpretations.ml" "$SCRIPT_DIR/source_basis_recursors.ml" "$SCRIPT_DIR/source_builtin_semantics.ml" "$SCRIPT_DIR/source_builtin_declarations.ml" "$SCRIPT_DIR/source_nat_availability.ml" "$SCRIPT_DIR/source_builtin_state.ml" "$SCRIPT_DIR/source_builtin_state_values.ml" "$SCRIPT_DIR/source_builtin_state_axioms.ml" "$SCRIPT_DIR/source_full_builtin_state.ml" "$SCRIPT_DIR/source_builtin_fold.ml" "$SCRIPT_DIR/source_nat_seed.ml" "$SCRIPT_DIR/source_builtin_initial.ml" "$SCRIPT_DIR/source_builtin_rejection.ml" "$SCRIPT_DIR/source_builtin_bytes.ml" "$SCRIPT_DIR/source_hole_frames.ml" "$SCRIPT_DIR/source_hole_spines.ml" "$SCRIPT_DIR/source_hole_closing.ml" "$SCRIPT_DIR/source_hole_values.ml" "$SCRIPT_DIR/source_off_domain.ml" "$SCRIPT_DIR/source_hole_application.ml" "$SCRIPT_DIR/source_tuple_values.ml" "$SCRIPT_DIR/source_field_towers.ml" "$SCRIPT_DIR/source_guarded_towers.ml" "$SCRIPT_DIR/source_guarded_types.ml" "$SCRIPT_DIR/source_ctor_sums.ml" "$SCRIPT_DIR/source_ctor_levels.ml" "$SCRIPT_DIR/source_ctor_operator.ml" "$SCRIPT_DIR/source_ctor_access.ml" "$SCRIPT_DIR/source_nonrecursive_fields.ml" "$SCRIPT_DIR/source_nonrecursive_carrier.ml" "$SCRIPT_DIR/source_hole_telescope.ml" "$SCRIPT_DIR/source_nonrecursive_bounds.ml" "$SCRIPT_DIR/source_hole_assignments.ml" "$SCRIPT_DIR/source_pushed_ctor_values.ml" "$SCRIPT_DIR/source_ordinary_positivity.ml" "$SCRIPT_DIR/source_ordinary_walk.ml" "$SCRIPT_DIR/source_ordinary_read.ml" "$SCRIPT_DIR/source_ordinary_fields.ml" "$SCRIPT_DIR/source_positivity_output.ml" "$SCRIPT_DIR/source_positivity_frames.ml" "$SCRIPT_DIR/source_field_frames.ml" "$SCRIPT_DIR/source_ordinary_ctor.ml" "$SCRIPT_DIR/source_ctor_output.ml" "$SCRIPT_DIR/source_telescope_read.ml" "$SCRIPT_DIR/source_checked_ctor.ml" "$SCRIPT_DIR/source_ctor_telescope.ml" "$SCRIPT_DIR/source_field_sort_runs.ml" "$SCRIPT_DIR/source_field_sort_semantics.ml" "$SCRIPT_DIR/source_type_reduction.ml" "$SCRIPT_DIR/source_positivity_red.ml" "$SCRIPT_DIR/source_type_context.ml" "$SCRIPT_DIR/source_normal_fields.ml" "$SCRIPT_DIR/source_normal_telescope.ml" "$SCRIPT_DIR/source_normal_tail.ml" "$SCRIPT_DIR/source_normal_grading.ml" "$SCRIPT_DIR/source_normal_closed.ml" "$SCRIPT_DIR/source_ctor_reading.ml" "$SCRIPT_DIR/source_ctor_return.ml" "$SCRIPT_DIR/source_member_holes.ml" "$SCRIPT_DIR/source_member_return.ml" "$SCRIPT_DIR/source_normal_leaves.ml" "$SCRIPT_DIR/source_normal_context.ml" "$SCRIPT_DIR/source_field_checked.ml" "$SCRIPT_DIR/source_open_fields.ml" "$SCRIPT_DIR/source_open_field_bounds.ml" "$SCRIPT_DIR/source_reopened_fields.ml" "$SCRIPT_DIR/source_checked_normal_bounds.ml" "$SCRIPT_DIR/source_binding_context.ml" "$SCRIPT_DIR/source_variable_context.ml" "$SCRIPT_DIR/source_known_variables.ml" "$SCRIPT_DIR/source_bound_variables.ml" "$SCRIPT_DIR/source_open_bindings.ml" "$SCRIPT_DIR/source_canonical_erasure.ml" "$SCRIPT_DIR/source_canonical_parameters.ml" "$SCRIPT_DIR/source_hole_annotations.ml" "$SCRIPT_DIR/source_canonical_context.ml" "$SCRIPT_DIR/source_replacement_known.ml" "$SCRIPT_DIR/source_parameter_context.ml" "$SCRIPT_DIR/source_crest_parameters.ml" "$SCRIPT_DIR/source_crest_apps.ml" "$SCRIPT_DIR/source_crest_opened.ml" "$SCRIPT_DIR/source_crest_bindings.ml" "$SCRIPT_DIR/source_hole_binding_scope.ml" "$SCRIPT_DIR/source_hole_binding_append.ml" "$SCRIPT_DIR/source_hole_bindings.ml" "$SCRIPT_DIR/source_block_bindings.ml" "$SCRIPT_DIR/source_crest_checked.ml" "$SCRIPT_DIR/source_telescope_context.ml" "$SCRIPT_DIR/source_parameter_satisfaction.ml" "$SCRIPT_DIR/source_block_crest.ml" "$SCRIPT_DIR/source_contextual_ctor.ml" "$SCRIPT_DIR/source_hole_satisfaction.ml" "$SCRIPT_DIR/source_parameter_specialization.ml" "$SCRIPT_DIR/source_member_satisfaction.ml" "$SCRIPT_DIR/source_member_context.ml" "$SCRIPT_DIR/source_block_satisfaction.ml" "$SCRIPT_DIR/source_parameter_context_type.ml" "$SCRIPT_DIR/source_parameter_domain.ml" "$SCRIPT_DIR/source_parameter_comparison.ml" "$SCRIPT_DIR/source_parameter_agreement.ml" "$SCRIPT_DIR/source_former_checked.ml" "$SCRIPT_DIR/source_accepted_parameters.ml" "$SCRIPT_DIR/source_former_parameters.ml" "$SCRIPT_DIR/source_block_parameter_fit.ml" "$SCRIPT_DIR/source_accepted_context.ml" "$SCRIPT_DIR/source_former_results.ml" "$SCRIPT_DIR/source_former_lookup.ml" "$SCRIPT_DIR/source_former_opening.ml" "$SCRIPT_DIR/source_accepted_candidate.ml" "$SCRIPT_DIR/source_accepted_lfp.ml" "$SCRIPT_DIR/source_curried_former.ml" "$SCRIPT_DIR/source_checked_former.ml" "$SCRIPT_DIR/source_named_former.ml" "$SCRIPT_DIR/source_former_fold.ml" "$SCRIPT_DIR/source_former_positions.ml" "$SCRIPT_DIR/source_accepted_former_model.ml" "$SCRIPT_DIR/source_former_values.ml" "$SCRIPT_DIR/source_nullary_carrier.ml" "$SCRIPT_DIR/source_former_items.ml" "$SCRIPT_DIR/source_unitlike_shape.ml" "$SCRIPT_DIR/source_hole_total.ml" "$SCRIPT_DIR/source_unitlike_values.ml" "$SCRIPT_DIR/source_constant_operator.ml" "$SCRIPT_DIR/source_depth_shift.ml" "$SCRIPT_DIR/source_depth_frames.ml" "$SCRIPT_DIR/source_depth_gap.ml" "$SCRIPT_DIR/source_shift_calls.ml" "$SCRIPT_DIR/source_shift_leaves.ml" "$SCRIPT_DIR/source_shift_guards.ml" "$SCRIPT_DIR/source_shift_reduction.ml" "$SCRIPT_DIR/source_shift_bulk.ml" "$SCRIPT_DIR/source_shift_infer_guards.ml" "$SCRIPT_DIR/source_shift_eager.ml" "$SCRIPT_DIR/source_shift_infer_atoms.ml" "$SCRIPT_DIR/source_shift_infer_checks.ml" "$SCRIPT_DIR/source_shift_application.ml" "$SCRIPT_DIR/source_shift_binders.ml" "$SCRIPT_DIR/source_shift_pi.ml" "$SCRIPT_DIR/source_shift_inference.ml" "$SCRIPT_DIR/source_inference_frame_atoms.ml" "$SCRIPT_DIR/source_inference_frame_compound.ml" "$SCRIPT_DIR/source_inference_frames.ml" "$SCRIPT_DIR/source_shift_literal.ml" "$SCRIPT_DIR/source_shift_native_calls.ml" "$SCRIPT_DIR/source_normal_frames.ml" "$SCRIPT_DIR/source_shift_native.ml" "$SCRIPT_DIR/source_normal_loop_frames.ml" "$SCRIPT_DIR/source_shift_normal.ml" "$SCRIPT_DIR/source_shift_opened.ml" "$SCRIPT_DIR/source_shift_lambdas.ml" "$SCRIPT_DIR/source_shift_spine.ml" "$SCRIPT_DIR/source_shift_quick.ml" "$SCRIPT_DIR/source_shift_equality_guards.ml" "$SCRIPT_DIR/source_shift_offset.ml" "$SCRIPT_DIR/source_shift_delta.ml" "$SCRIPT_DIR/source_delta_frames.ml" "$SCRIPT_DIR/source_head_tests.ml" "$SCRIPT_DIR/source_lazy_step_frames.ml" "$SCRIPT_DIR/source_lazy_loop_frames.ml" "$SCRIPT_DIR/source_projection_select.ml" "$SCRIPT_DIR/source_shift_projection.ml" "$SCRIPT_DIR/source_shift_reader_wrappers.ml" "$SCRIPT_DIR/source_shift_prop_reader.ml" "$SCRIPT_DIR/source_shift_proof_irrel.ml" "$SCRIPT_DIR/source_shift_lazy_step.ml" "$SCRIPT_DIR/source_shift_lazy_loop.ml" "$SCRIPT_DIR/source_shift_lazy_projection.ml" "$SCRIPT_DIR/source_shift_structure.ml" "$SCRIPT_DIR/source_shift_unit.ml" "$SCRIPT_DIR/source_shift_eta.ml" "$SCRIPT_DIR/source_shift_stuck_parts.ml" "$SCRIPT_DIR/source_shift_stuck.ml" "$SCRIPT_DIR/source_shift_equality_tail.ml" "$SCRIPT_DIR/source_shift_equality_body.ml" "$SCRIPT_DIR/source_shift_iota_lists.ml" "$SCRIPT_DIR/source_shift_fabrication.ml" "$SCRIPT_DIR/source_major_branches.ml" "$SCRIPT_DIR/source_shift_major_branches.ml" "$SCRIPT_DIR/source_shift_major_conversion.ml" "$SCRIPT_DIR/source_shift_major_literal.ml" "$SCRIPT_DIR/source_shift_major_preparation.ml" "$SCRIPT_DIR/source_rule_scope.ml" "$SCRIPT_DIR/source_shift_fire_check.ml" "$SCRIPT_DIR/source_shift_iota_prepared.ml" "$SCRIPT_DIR/source_shift_iota_run.ml" "$SCRIPT_DIR/source_shift_core_app.ml" "$SCRIPT_DIR/source_shift_core_projection.ml" "$SCRIPT_DIR/source_shift_core_body.ml" "$SCRIPT_DIR/source_structural_knot.ml" "$SCRIPT_DIR/source_rule_rhs_install.ml" "$SCRIPT_DIR/source_nested_pins.ml" "$SCRIPT_DIR/source_rec_scope.ml" "$SCRIPT_DIR/source_rec_indices.ml" "$SCRIPT_DIR/source_stored_rec_scope.ml" "$SCRIPT_DIR/source_rule_scope_install.ml" "$SCRIPT_DIR/source_installed_structural.ml" "$SCRIPT_DIR/source_block_iota_scopes.ml" "$SCRIPT_DIR/source_block_iota_install.ml" "$SCRIPT_DIR/source_basis_iota_scope.ml" "$SCRIPT_DIR/source_declaration_iota_scope.ml" "$SCRIPT_DIR/source_block_decl_scope.ml" "$SCRIPT_DIR/source_block_scope_install.ml" "$SCRIPT_DIR/source_full_decl_scope.ml" "$SCRIPT_DIR/source_accepted_structural.ml" "$SCRIPT_DIR/source_accepted_gaps.ml" "$SCRIPT_DIR/source_gap_operations.ml" "$SCRIPT_DIR/source_positivity_gaps.ml" "$SCRIPT_DIR/source_accepted_positivity.ml" "$SCRIPT_DIR/source_nonrecursive_syntax.ml" "$SCRIPT_DIR/source_domain_gaps.ml" "$SCRIPT_DIR/source_field_gaps.ml" "$SCRIPT_DIR/source_nonrecursive_telescope.ml" "$SCRIPT_DIR/source_nonrecursive_instantiation.ml" "$SCRIPT_DIR/source_nonrecursive_replacement.ml" "$SCRIPT_DIR/source_nonrecursive_crest.ml" "$SCRIPT_DIR/source_nonrecursive_accepted.ml" "$SCRIPT_DIR/source_nonrecursive_output.ml" "$SCRIPT_DIR/source_nonrecursive_record.ml" "$SCRIPT_DIR/source_constructor_reading_parts.ml" "$SCRIPT_DIR/source_constructor_closed_record.ml" "$SCRIPT_DIR/source_constructor_closed_list.ml" "$SCRIPT_DIR/source_constructor_rows.ml" "$SCRIPT_DIR/source_constructor_family.ml" "$SCRIPT_DIR/source_recorded_unitlike.ml" "$SCRIPT_DIR/source_recorded_unitlike_shape.ml" "$SCRIPT_DIR/source_recorded_unitlike_value.ml" "$SCRIPT_DIR/source_former_unit_install.ml" "$SCRIPT_DIR/source_accepted_former_unitlike.ml" "$SCRIPT_DIR/source_nonrecursive_root.ml" "$SCRIPT_DIR/source_constructor_indices.ml" "$SCRIPT_DIR/source_accepted_root_records.ml" "$SCRIPT_DIR/source_nonrecursive_former_install.ml" "$SCRIPT_DIR/source_former_eta_fresh.ml" "$SCRIPT_DIR/source_former_eta_install.ml" "$SCRIPT_DIR/source_accepted_former_eta.ml" "$SCRIPT_DIR/source_former_projection_install.ml" "$SCRIPT_DIR/source_nonrecursive_former_structure.ml" "$SCRIPT_DIR/source_former_native_install.ml" "$SCRIPT_DIR/source_former_builtin_install.ml" "$SCRIPT_DIR/source_accepted_former_builtin.ml" "$SCRIPT_DIR/source_nonrecursive_former_state.ml" "$SCRIPT_DIR/source_former_context_transfer.ml" "$SCRIPT_DIR/source_constructor_run_rows.ml" "$SCRIPT_DIR/source_constructor_semantic_rows.ml" "$SCRIPT_DIR/source_nonrecursive_constructor_semantics.ml" "$SCRIPT_DIR/source_typed_field_transfer.ml" "$SCRIPT_DIR/source_resolution_syntax.ml" "$SCRIPT_DIR/source_resolution_reading.ml" "$SCRIPT_DIR/source_resolution_fields.ml" "$SCRIPT_DIR/source_resolution_infer_atoms.ml" "$SCRIPT_DIR/source_resolution_inference.ml" "$SCRIPT_DIR/source_resolution_literals.ml" "$SCRIPT_DIR/source_resolution_native.ml" "$SCRIPT_DIR/source_resolution_major.ml" "$SCRIPT_DIR/source_resolution_iota.ml" "$SCRIPT_DIR/source_resolution_projection.ml" "$SCRIPT_DIR/source_resolution_core.ml" "$SCRIPT_DIR/source_resolution_normal.ml" "$SCRIPT_DIR/source_resolution_knot.ml" "$SCRIPT_DIR/source_resolution_stored.ml" "$SCRIPT_DIR/source_resolution_install.ml" "$SCRIPT_DIR/source_resolution_positivity.ml" "$SCRIPT_DIR/source_resolution_formers.ml" "$SCRIPT_DIR/source_resolution_record.ml" "$SCRIPT_DIR/source_resolution_crest.ml" "$SCRIPT_DIR/source_resolution_domains.ml" "$SCRIPT_DIR/source_resolution_domain_crest.ml" "$SCRIPT_DIR/source_resolution_pullback.ml" "$SCRIPT_DIR/source_resolution_context.ml" "$SCRIPT_DIR/source_resolution_read_domains.ml" "$SCRIPT_DIR/source_resolution_accepted_domains.ml" "$SCRIPT_DIR/source_resolution_ctor_checks.ml" "$SCRIPT_DIR/source_resolution_ctor_rows.ml" "$SCRIPT_DIR/source_resolution_root.ml" "$SCRIPT_DIR/source_resolution_semantic_rows.ml" "$SCRIPT_DIR/source_nonrecursive_prior_fields.ml" "$SCRIPT_DIR/source_normal_field_bounds.ml" "$SCRIPT_DIR/source_resolution_constructor_store.ml" "$SCRIPT_DIR/source_resolution_rec_checks.ml" "$SCRIPT_DIR/source_resolution_rec_names.ml" "$SCRIPT_DIR/source_resolution_rec_store.ml" "$SCRIPT_DIR/source_resolution_block_store.ml" "$SCRIPT_DIR/source_resolution_basis_store.ml" "$SCRIPT_DIR/source_resolution_declaration_store.ml" "$SCRIPT_DIR/source_resolution_table_store.ml" "$SCRIPT_DIR/source_resolution_table_fold.ml" "$SCRIPT_DIR/source_resolution_lookup_growth.ml" "$SCRIPT_DIR/source_resolution_block_growth.ml" "$SCRIPT_DIR/source_resolution_declaration_growth.ml" "$BUILD_DIR/"
sed '/^needs "pair.ml";;/d' "$HOLLIGHT_DIR/compute.ml" > "$BUILD_DIR/compute_runtime.ml"
source "$SCRIPT_DIR/build_foundation.sh"
compile_foundation "$BUILD_DIR"

echo "Compiling con_leche.ml and tests.ml against HOL Light kernel..."
ocamlc -g -w -a -I "$OCAMLLIB" -I "$OCAMLLIB/stublibs" -I "$OCAMLLIB/unix" -I "$ZARITH_DIR" -I "$HOLLIGHT_DIR" -I "$BUILD_DIR" \
  -open Hol_loader -open Hol_fast \
  -pp "camlp5r -I $CAMLP5LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo" \
  -c "$BUILD_DIR/con_leche.ml"

# Graded Nat iota laws, complete frontend, and proof-producing scanner tests.
frontend_opens=(-open Hol_loader -open Hol_fast -open Con_leche)
FRONTEND_OBJECTS=()
for frontend_module in Level_compare Level_zeroness Source_literals Source_syntax Source_list_inst Source_frame Spine_model Source_parameters Graded_context Source_context Graded_kernel Graded_eta Io_grade Source_claims Source_constants Source_io Source_io_app Source_io_let Source_inference Source_literal_sound Source_full Source_reduction Source_io_pi Source_delta Source_literal_ops Source_defeq Source_lambda Source_binder Source_quick Source_eta Source_prop_point Source_proof_irrel Source_projection Source_prop_execution Source_judgments Source_universes Recursor_transfer Plain_rule Nat_iota Nat_plain_rules Source_iota Source_iota_certificates Source_iota_nat Source_nat_reduction Source_major Source_nat_execution Source_iota_facts Source_major_sound Source_quot_execution Source_telescope Source_iota_fit Source_quot_reduction Quot_rule_values Quot_spine_values Quot_rule_graded Quot_lift_reduction Source_quot_certificates Source_quot_fire Source_quot_lift Source_whnf_core Source_whnf_core_sound Source_nat_arithmetic Source_native Source_whnf_loop Source_whnf_loop_sound Source_prop_read Source_certificates Source_defeq_body Source_knot Source_knot_shapes Source_knot_prop Source_infer_full_sound Source_infer_io_sound Source_certificate_sound Source_delta_sound Source_lazy_step_sound Source_lazy_loop_sound Source_lazy_projection_sound Source_compare_sound Source_equality_sound Source_stuck_cases Source_stuck_sound Source_offset_sound Source_argument Source_equality_execution Source_native_values Source_native_sound Source_native_execution Source_prop_inst Source_prop_wrappers Source_identity_syntax Source_identity_reduction Source_identity_unwrap Source_prop_levels Source_type_former Source_type_application Source_prop_opening Source_prop_binder Source_type_head Source_type_sort Source_level_support Source_fast_head Source_fast_point Source_semantic_services Source_knot_sound Source_declaration_checks Source_declaration_semantics Source_value_install Source_value_scope Source_basis_syntax Source_canon Source_canon_info Source_pins Source_basis_stage Source_basis_scope Source_basis_grading Source_zero_grading Source_nat_grading Source_eq_signatures Source_eq_recursor Source_eq_grading Source_quot_signatures Source_quot_lift_signature Source_quot_ind_signature Source_quot_sound_signature Source_quot_grading Source_basis_model Source_quotient_stage Source_and_pin Source_axiom_pins Source_trust_pins Source_trust_stage Source_axiom_install Source_trust_compiler_model Source_logic_values Source_propext_values Source_choice_values Source_axiom_readings Source_axiom_members Source_standard_axiom_model Source_identity_certificate Source_reduce_certificate Source_of_reduce_model Source_axiom_stage Source_axiom_model Source_reduce_retained Source_reduce_persistence Source_axiom_persistence Source_nat_pins Source_nat_equations Source_nat_structural Source_nat_context Source_nat_fragment Source_nat_signatures Source_nat_substitution Source_nat_reading Source_nat_reading_grade Source_nat_term_typing Source_nat_equation_typing Source_nat_install_facts Source_nat_install_context Source_nat_installed_equation Source_nat_certificate_install Source_nat_growth Source_nat_invariant Source_nat_certified_install Source_nat_recurrence Source_nat_ground_context Source_nat_equation_laws Source_nat_ground_result Source_nat_retained Source_nat_wf_pins Source_nat_wf_statements Source_nat_wf_checks Source_nat_wf_runs Source_nat_definition_stage Source_checked_term Source_nat_wf_claims Source_nat_wf_fragment Source_nat_wf_context Source_nat_wf_reading Source_nat_wf_reading_grade Source_nat_wf_eq_typing Source_nat_wf_statement_typing Source_nat_wf_equality Source_nat_wf_applied Source_nat_wf_transport Source_nat_wf_realize Source_nat_wf_installation Source_nat_wf_clauses Source_nat_wf_install_facts Source_nat_wf_holds Source_nat_wf_accepted Source_nat_wf_invariant Source_nat_wf_certified_install Source_nat_wf_retained Source_nat_wf_operand_typing Source_nat_wf_value_clauses Source_nat_wf_ground_context Source_nat_wf_arithmetic Source_nat_wf_structural_values Source_nat_wf_divmod_clauses Source_nat_wf_divmod Source_nat_wf_gcd Source_nat_wf_shift Source_nat_bit_recurrence Source_nat_wf_bits Source_nat_native_result Source_nat_native_services Source_native_certified_knot Source_block_shape Source_block_parts Source_inductive_stage Source_check_decl Source_basis_native Source_decl_native Source_basis_reduce Source_block_metadata Source_block_telescope Source_block_formers Source_block_constructors Source_nest_records Source_nest_syntax Source_nest_context Source_nest_fields Source_nest_frames Source_nest_walk Source_nest_root Source_class_read Source_class_records Source_class_generate Source_target_params Source_target_major Source_class_fields Source_class_targets Source_rec_names Source_rec_typecheck Source_rec_rulecheck Source_rec_stage Source_rec_store Source_table_records Source_table_flatten Source_projection_syntax Source_projection_install Source_block_pass_records Source_block_pass Source_block_tail Source_table_invariant Source_full_dispatch Source_block_table_invariant Source_block_retention Source_result_geometry Source_full_invariant Source_full_models Source_prepare_front Source_front_shape Source_used_constants Source_hoist_index Source_hoist_degree Source_hoist_walk Source_hoist_measure Source_hoist_adequacy Source_hoist_targets Source_hoist_keys Source_sort_merge Source_sort_split Source_sort_unique Source_sort_shape Source_hoist_sort Source_front_size Source_preparation Source_eq_execution Eq_rule_values Eq_spine_values Eq_rule_graded Eq_iota_reduction Source_eq_reduction Source_major_noneta Source_nat_prepared Source_argument_point Source_nat_major Source_nat_ctor_levels Source_nat_knot_reduction Source_nat_dispatch Source_certified_spine Source_quot_prepared_fire Source_quot_certificate_spine Source_quot_prepared_value Source_quot_prepared_execution Source_argument_certified Source_quot_major Source_quot_any_levels Source_quot_knot_reduction Source_quot_ind_prepared_execution Source_quot_ind_knot_reduction Source_rec_dispatch Source_eq_dispatch Source_quot_dispatch Source_bulk_syntax Source_bulk_reading Source_bulk_grading Source_bulk_prefix Source_projection_run Source_projection_frames Source_projection_reading Source_projection_types Source_projection_typed Source_projection_inference Source_projection_services Source_projection_fields Source_projection_selected Source_projection_reduction Source_projection_recursive Source_projection_persistence Source_table_scope Source_full_scope Source_table_names Source_table_ctor_presence Source_table_ctor_retention Source_full_table_names Source_unit_execution Source_io_normal_member Source_unit_types Source_unit_certificate Source_unit_knot Source_unit_persistence Source_comparison_values Source_structure_eta_execution Source_eta_values Source_structure_eta_values Source_structure_eta_certificate Source_structure_knot Source_eta_persistence Source_structure_transfer Source_basis_structure Source_basis_heads Source_basis_projection Source_structure_services Source_structure_invariant Source_structure_declarations Source_builtin_recursors Source_builtin_transfer Source_basis_interpretations Source_basis_recursors Source_builtin_semantics Source_builtin_declarations Source_nat_availability Source_builtin_state Source_builtin_state_values Source_builtin_state_axioms Source_full_builtin_state Source_builtin_fold Source_nat_seed Source_builtin_initial Source_builtin_rejection Source_empty_knot Source_prelude_bytes Scan Export_c Full_false Source_byte_pipeline Source_byte_scope Source_builtin_bytes Source_hole_frames Source_hole_spines Source_hole_closing Source_hole_values Source_off_domain Source_hole_application Source_tuple_values Source_field_towers Source_guarded_towers Source_guarded_types Source_ctor_sums Source_ctor_levels Source_ctor_operator Source_ctor_access Source_nonrecursive_fields Source_nonrecursive_carrier Source_hole_telescope Source_nonrecursive_bounds Source_hole_assignments Source_pushed_ctor_values Source_ordinary_positivity Source_ordinary_walk Source_ordinary_read Source_ordinary_fields Source_positivity_output Source_positivity_frames Source_field_frames Source_ordinary_ctor Source_ctor_output Source_telescope_read Source_checked_ctor Source_ctor_telescope Source_field_sort_runs Source_field_sort_semantics Source_type_reduction Source_positivity_red Source_type_context Source_normal_fields Source_normal_telescope Source_normal_tail Source_normal_grading Source_normal_closed Source_ctor_reading Source_ctor_return Source_member_holes Source_member_return Source_normal_leaves Source_normal_context Source_field_checked Source_open_fields Source_open_field_bounds Source_reopened_fields Source_checked_normal_bounds Source_binding_context Source_variable_context Source_known_variables Source_bound_variables Source_open_bindings Source_canonical_erasure Source_canonical_parameters Source_hole_annotations Source_canonical_context Source_replacement_known Source_parameter_context Source_crest_parameters Source_crest_apps Source_crest_opened Source_crest_bindings Source_hole_binding_scope Source_hole_binding_append Source_hole_bindings Source_block_bindings Source_crest_checked Source_telescope_context Source_parameter_satisfaction Source_block_crest Source_contextual_ctor Source_hole_satisfaction Source_parameter_specialization Source_member_satisfaction Source_member_context Source_block_satisfaction Source_parameter_context_type Source_parameter_domain Source_parameter_comparison Source_parameter_agreement Source_former_checked Source_accepted_parameters Source_former_parameters Source_block_parameter_fit Source_accepted_context Source_former_results Source_former_lookup Source_former_opening Source_accepted_candidate Source_accepted_lfp Source_curried_former Source_checked_former Source_named_former Source_former_fold Source_former_positions Source_accepted_former_model Source_former_values Source_nullary_carrier Source_former_items Source_unitlike_shape Source_hole_total Source_unitlike_values Source_constant_operator Source_depth_shift Source_depth_frames Source_depth_gap Source_shift_calls Source_shift_leaves Source_shift_guards Source_shift_reduction Source_shift_bulk Source_shift_infer_guards Source_shift_eager Source_shift_infer_atoms Source_shift_infer_checks Source_shift_application Source_shift_binders Source_shift_pi Source_shift_inference Source_inference_frame_atoms Source_inference_frame_compound Source_inference_frames Source_shift_literal Source_shift_native_calls Source_normal_frames Source_shift_native Source_normal_loop_frames Source_shift_normal Source_shift_opened Source_shift_lambdas Source_shift_spine Source_shift_quick Source_shift_equality_guards Source_shift_offset Source_shift_delta Source_delta_frames Source_head_tests Source_lazy_step_frames Source_lazy_loop_frames Source_projection_select Source_shift_projection Source_shift_reader_wrappers Source_shift_prop_reader Source_shift_proof_irrel Source_shift_lazy_step Source_shift_lazy_loop Source_shift_lazy_projection Source_shift_structure Source_shift_unit Source_shift_eta Source_shift_stuck_parts Source_shift_stuck Source_shift_equality_tail Source_shift_equality_body Source_shift_iota_lists Source_shift_fabrication Source_major_branches Source_shift_major_branches Source_shift_major_conversion Source_shift_major_literal Source_shift_major_preparation Source_rule_scope Source_shift_fire_check Source_shift_iota_prepared Source_shift_iota_run Source_shift_core_app Source_shift_core_projection Source_shift_core_body Source_structural_knot Source_rule_rhs_install Source_nested_pins Source_rec_scope Source_rec_indices Source_stored_rec_scope Source_rule_scope_install Source_installed_structural Source_block_iota_scopes Source_block_iota_install Source_basis_iota_scope Source_declaration_iota_scope Source_block_decl_scope Source_block_scope_install Source_full_decl_scope Source_accepted_structural Source_accepted_gaps Source_gap_operations Source_positivity_gaps Source_accepted_positivity Source_nonrecursive_syntax Source_domain_gaps Source_field_gaps Source_nonrecursive_telescope Source_nonrecursive_instantiation Source_nonrecursive_replacement Source_nonrecursive_crest Source_nonrecursive_accepted Source_nonrecursive_output Source_nonrecursive_record Source_constructor_reading_parts Source_constructor_closed_record Source_constructor_closed_list Source_constructor_rows Source_constructor_family Source_recorded_unitlike Source_recorded_unitlike_shape Source_recorded_unitlike_value Source_former_unit_install Source_accepted_former_unitlike Source_nonrecursive_root Source_constructor_indices Source_accepted_root_records Source_nonrecursive_former_install Source_former_eta_fresh Source_former_eta_install Source_accepted_former_eta Source_former_projection_install Source_nonrecursive_former_structure Source_former_native_install Source_former_builtin_install Source_accepted_former_builtin Source_nonrecursive_former_state Source_former_context_transfer Source_constructor_run_rows Source_constructor_semantic_rows Source_nonrecursive_constructor_semantics Source_typed_field_transfer Source_resolution_syntax Source_resolution_reading Source_resolution_fields Source_resolution_infer_atoms Source_resolution_inference Source_resolution_literals Source_resolution_native Source_resolution_major Source_resolution_iota Source_resolution_projection Source_resolution_core Source_resolution_normal Source_resolution_knot Source_resolution_stored Source_resolution_install Source_resolution_positivity Source_resolution_formers Source_resolution_record Source_resolution_crest Source_resolution_domains Source_resolution_domain_crest Source_resolution_pullback Source_resolution_context Source_resolution_read_domains Source_resolution_accepted_domains Source_resolution_ctor_checks Source_resolution_ctor_rows Source_resolution_root Source_resolution_semantic_rows Source_nonrecursive_prior_fields Source_normal_field_bounds Source_resolution_constructor_store Source_resolution_rec_checks Source_resolution_rec_names Source_resolution_rec_store Source_resolution_block_store Source_resolution_basis_store Source_resolution_declaration_store Source_resolution_table_store Source_resolution_table_fold Source_resolution_lookup_growth Source_resolution_block_growth Source_resolution_declaration_growth Compute_runtime Level_compare_tests Scan_tests; do
  frontend_source="$(printf '%s' "$frontend_module" | tr '[:upper:]' '[:lower:]')"
  current_frontend_opens=("${frontend_opens[@]}")
  if [ "$frontend_module" = Compute_runtime ]; then
    current_frontend_opens=(-open Hol_loader -open Hol_fast)
  fi
  ocamlc -g -w -a -I "$OCAMLLIB" -I "$OCAMLLIB/unix" -I "$ZARITH_DIR" -I "$HOLLIGHT_DIR" -I "$BUILD_DIR" \
    "${current_frontend_opens[@]}" \
    -pp "camlp5r -I $CAMLP5LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo" \
    -c "$BUILD_DIR/$frontend_source.ml"
  FRONTEND_OBJECTS+=("$BUILD_DIR/$frontend_source.cmo")
  frontend_opens+=(-open "$frontend_module")
done

ocamlc -g -w -a -I "$OCAMLLIB" -I "$OCAMLLIB/stublibs" -I "$OCAMLLIB/unix" -I "$ZARITH_DIR" -I "$HOLLIGHT_DIR" -I "$BUILD_DIR" \
  -open Hol_loader -open Hol_fast -open Con_leche \
  -pp "camlp5r -I $CAMLP5LIB pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I $HOLLIGHT_DIR pa_j.cmo" \
  -c "$BUILD_DIR/tests.ml"

ocamlc -g -w -a -I "$OCAMLLIB" -I "$OCAMLLIB/stublibs" -I "$OCAMLLIB/unix" -I "$ZARITH_DIR" -I "$HOLLIGHT_DIR" -I "$BUILD_DIR" \
  unix.cma zarith.cma "$HOLLIGHT_DIR/bignum.cmo" "$HOLLIGHT_DIR/hol_loader.cmo" "$HOLLIGHT_DIR/hol_fast.cmo" \
  "${FOUNDATION_OBJECTS[@]}" "$BUILD_DIR/con_leche.cmo" "${FRONTEND_OBJECTS[@]}" "$BUILD_DIR/tests.cmo" \
  -o "$BIN_OUT"

echo "Executing HOL Light proof verification and executable test suite..."
ocamlrun -I "$OCAMLLIB/stublibs" -I "$ZARITH_DIR" "$BIN_OUT"
