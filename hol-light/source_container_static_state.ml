(* Concrete constructor companions for the recorded expandable families.
   The operational former scope remains a separate invariant. *)
open Con_leche;;
open Source_stored_lfp_shape;;
open Source_stored_field_bounds_state;;
open Source_stored_injection_law;;
open Source_stored_positive_indices;;
open Source_stored_ctor_syntax_state;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_results;;
open Source_stored_ctor_values;;
open Source_stored_ctor_parameters;;
open Source_stored_ctor_return_arities;;
open Source_resolution_reading;;
open Source_declaration_checks;;
let SOURCE_LFP_CONTAINER_STATIC_STATE = new_definition
 `source_lfpContainerStaticState S cval env blocks <=>
   source_lfpShapeCoverage blocks /\ source_lfpFieldBoundCoverage S blocks /\
   source_lfpInjectionCoverage S blocks /\ source_lfpPositiveIndexCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\ source_lfpCtorValueCoverage S cval env blocks /\
   source_lfpCtorParameterCoverage S cval env blocks /\ source_lfpCtorReturnArityCoverage env blocks`;;
let SOURCE_LFP_CONTAINER_STATIC_EMPTY = prove
 (`!S cval env. source_lfpContainerStaticState S cval env []`,
  REWRITE_TAC[SOURCE_LFP_CONTAINER_STATIC_STATE;SOURCE_LFP_SHAPE_EMPTY;
   SOURCE_LFP_FIELD_BOUND_COVERAGE_EMPTY;SOURCE_INJECTION_COVERAGE_EMPTY;
   SOURCE_POSITIVE_INDEX_COVERAGE_EMPTY;SOURCE_LFP_CTOR_SYNTAX_EMPTY;
   SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE_EMPTY;SOURCE_LFP_CTOR_RESULT_COVERAGE_EMPTY;
   SOURCE_LFP_CTOR_VALUE_COVERAGE_EMPTY;SOURCE_LFP_CTOR_PARAMETER_COVERAGE_EMPTY;
   SOURCE_LFP_CTOR_RETURN_ARITY_COVERAGE_EMPTY]);;
let SOURCE_LFP_CONTAINER_STATIC_RETAINED = prove
 (`!S cval env nextval next blocks.
   source_lfpContainerStaticState S cval env blocks /\ source_retainedNames cval env nextval next ==>
   source_lfpContainerStaticState S nextval next blocks`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_CONTAINER_STATIC_STATE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n ci. Env_find env n=SOME ci ==> Env_find next n=SOME ci` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RETAINED_NAMES;SOURCE_RESOLVED;distinctness "option"];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CTOR_SYNTAX_COVERAGE_EXTEND THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE_EXTEND THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LFP_CTOR_RESULT_COVERAGE_EXTEND THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LFP_CTOR_VALUE_COVERAGE_RETAINED THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LFP_CTOR_PARAMETER_COVERAGE_RETAINED THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LFP_CTOR_RETURN_ARITY_COVERAGE_EXTEND THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[]]);;
let SOURCE_LFP_CONTAINER_STATIC_APPEND = prove
 (`!S cval env blocks D. source_lfpContainerStaticState S cval env blocks /\
   source_lfpTableShape D /\ source_lfpFieldBounds S D /\ source_lfpInjectionLaw S D /\
   source_lfpPositiveIndices D /\ source_lfpCtorSyntax D env /\ source_lfpCtorReturnGuards D env /\
   source_lfpCtorResults D env /\ source_lfpCtorValues S D cval env /\
   source_lfpCtorParameters S D cval env /\ source_lfpCtorReturnArities D env ==>
   source_lfpContainerStaticState S cval env(APPEND blocks[D])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_CONTAINER_STATIC_STATE] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_SHAPE_APPEND];
    ASM_MESON_TAC[SOURCE_LFP_FIELD_BOUND_COVERAGE_APPEND];
    REWRITE_TAC[SOURCE_LFP_INJECTION_COVERAGE;MEM_APPEND;MEM] THEN ASM_MESON_TAC[SOURCE_LFP_INJECTION_COVERAGE];
    REWRITE_TAC[SOURCE_LFP_POSITIVE_INDEX_COVERAGE;MEM_APPEND;MEM] THEN ASM_MESON_TAC[SOURCE_LFP_POSITIVE_INDEX_COVERAGE];
    ASM_MESON_TAC[SOURCE_LFP_CTOR_SYNTAX_APPEND];
    ASM_MESON_TAC[SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE_APPEND];
    ASM_MESON_TAC[SOURCE_LFP_CTOR_RESULT_COVERAGE_APPEND];
    ASM_MESON_TAC[SOURCE_LFP_CTOR_VALUE_COVERAGE_APPEND];
    ASM_MESON_TAC[SOURCE_LFP_CTOR_PARAMETER_COVERAGE_APPEND];
    ASM_MESON_TAC[SOURCE_LFP_CTOR_RETURN_ARITY_COVERAGE_APPEND]]);;
let source_container_static_state_theorems=[
 "SOURCE_LFP_CONTAINER_STATIC_EMPTY",SOURCE_LFP_CONTAINER_STATIC_EMPTY;
 "SOURCE_LFP_CONTAINER_STATIC_RETAINED",SOURCE_LFP_CONTAINER_STATIC_RETAINED;
 "SOURCE_LFP_CONTAINER_STATIC_APPEND",SOURCE_LFP_CONTAINER_STATIC_APPEND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER STATIC STATE VERIFIED] %s\n%!" name)source_container_static_state_theorems;;
