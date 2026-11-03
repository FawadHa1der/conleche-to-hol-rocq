(* Constant claims use the source's preserving universe substitution only
   after the declaration's closedness and parameter-coverage checks. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_frame;;
open Spine_model;;
open Graded_context;;
open Source_context;;
open Graded_kernel;;
open Source_claims;;
open Source_parameters;;
let SOURCE_ZERO_RANGE_SCOPED = prove
 (`!e d. source_fvarRange e = 0 ==> source_wscoped d e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE; SOURCE_WSCOPED; LEVEL_MAX_ZERO; NOT_SUC] THEN MESON_TAC[]);;
let SOURCE_ZERO_RANGE_LEAVES = prove
 (`!e. source_fvarRange e = 0 ==> source_fvarLeaves e = []`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE; SOURCE_FVARLEAVES; LEVEL_MAX_ZERO; NOT_SUC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[APPEND]);;
let SOURCE_CLOSED_FRAME = prove
 (`!e d. source_fvarRange e = 0 /\ source_bvarBound e = 0 ==> source_frame d e`,
  REWRITE_TAC[SOURCE_FRAME; SOURCE_LEAVES_BOUNDED] THEN
  SIMP_TAC[SOURCE_ZERO_RANGE_SCOPED; SOURCE_ZERO_RANGE_LEAVES; MEM]);;
let SOURCE_INSTL_RANGE = prove
 (`!e ks us. source_fvarRange (instL ks us e) = source_fvarRange e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[instL; SOURCE_FVARRANGE] THEN MESON_TAC[]);;
let SOURCE_INSTL_BOUND = prove
 (`!e ks us. source_bvarBound (instL ks us e) = source_bvarBound e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[instL; SOURCE_BVARBOUND] THEN MESON_TAC[]);;
let SOURCE_CLOSED_WITH_PARAMS = new_definition
 `source_closedWithParams ks e <=> source_exprParams ks e /\ source_fvarRange e = 0 /\ source_bvarBound e = 0`;;
let SOURCE_INSTANTIATE_CLOSED = prove
 (`!e ks us. source_closedWithParams ks e /\ LENGTH ks = LENGTH us ==>
    source_fvarRange (source_instantiateLevels ks us e) = 0 /\ source_bvarBound (source_instantiateLevels ks us e) = 0`,
  REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS] THEN
  SIMP_TAC[SOURCE_INSTANTIATE_LEVELS_LEGACY; SOURCE_INSTL_RANGE; SOURCE_INSTL_BOUND]);;
let () = Printf.printf "[SOURCE CONSTANTS] SOURCE_CONSTANT_INFER\n%!";;
let SOURCE_CONSTANT_INFER = prove
 (`!S cval env phi d c us ci. GradedEnvModel S env cval /\ Env_find env c = SOME ci /\
    LENGTH us = LENGTH (cv_lparams (toConstantVal ci)) /\
    source_closedWithParams (cv_lparams (toConstantVal ci)) (cv_type (toConstantVal ci)) ==>
    source_fullClaim S cval env phi d (EConst c us)
      (source_instantiateLevels (cv_lparams (toConstantVal ci)) us (cv_type (toConstantVal ci)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange (source_instantiateLevels (cv_lparams (toConstantVal ci)) us (cv_type (toConstantVal ci))) = 0 /\
    source_bvarBound (source_instantiateLevels (cv_lparams (toConstantVal ci)) us (cv_type (toConstantVal ci))) = 0`
    STRIP_ASSUME_TAC THENL [MATCH_MP_TAC SOURCE_INSTANTIATE_CLOSED THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FULL_CLAIM] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[SOURCE_LEAVES_SUB; SOURCE_ZERO_RANGE_LEAVES; MEM]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; SOURCE_CLOSE_NO_FVARS] THEN
  SUBGOAL_THEN `source_instantiateLevels (cv_lparams (toConstantVal ci)) us (cv_type (toConstantVal ci)) =
    instL (cv_lparams (toConstantVal ci)) us (cv_type (toConstantVal ci))` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_INSTANTIATE_LEVELS_LEGACY THEN ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS]; ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[GradedDenoted] THEN EXISTS_TAC `ci:constant_info` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_GRADEDTY] THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `c:kname`; `ci:constant_info`;
    `phi:kname->num`; `rho:num->V`; `us:klevel list`] GEM_TYPE) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let () = Printf.printf "[SOURCE CONSTANTS] SOURCE_CONSTANT_DELTA\n%!";;
let SOURCE_CONSTANT_DELTA = prove
 (`!S cval env phi d c us ci value. GradedEnvModel S env cval /\ Env_find env c = SOME ci /\ const_value ci = SOME value /\
    LENGTH us = LENGTH (cv_lparams (toConstantVal ci)) /\ source_closedWithParams (cv_lparams (toConstantVal ci)) value ==>
    source_redClaim S cval env phi d (EConst c us) (source_instantiateLevels (cv_lparams (toConstantVal ci)) us value)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange (source_instantiateLevels (cv_lparams (toConstantVal ci)) us value) = 0 /\
    source_bvarBound (source_instantiateLevels (cv_lparams (toConstantVal ci)) us value) = 0`
    STRIP_ASSUME_TAC THENL [MATCH_MP_TAC SOURCE_INSTANTIATE_CLOSED THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[SOURCE_LEAVES_SUB; SOURCE_ZERO_RANGE_LEAVES; MEM]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; SOURCE_CLOSE_NO_FVARS] THEN
  SUBGOAL_THEN `source_instantiateLevels (cv_lparams (toConstantVal ci)) us value = instL (cv_lparams (toConstantVal ci)) us value` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_INSTANTIATE_LEVELS_LEGACY THEN ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTERP_ECONST_SOME] THEN MATCH_MP_TAC GEM_UNFOLD THEN ASM_REWRITE_TAC[]);;
let source_constants_theorems = [
  "SOURCE_ZERO_RANGE_SCOPED",SOURCE_ZERO_RANGE_SCOPED;
  "SOURCE_ZERO_RANGE_LEAVES",SOURCE_ZERO_RANGE_LEAVES;
  "SOURCE_CLOSED_FRAME",SOURCE_CLOSED_FRAME;
  "SOURCE_INSTL_RANGE",SOURCE_INSTL_RANGE;
  "SOURCE_INSTL_BOUND",SOURCE_INSTL_BOUND;
  "SOURCE_INSTANTIATE_CLOSED",SOURCE_INSTANTIATE_CLOSED;
  "SOURCE_CONSTANT_INFER",SOURCE_CONSTANT_INFER;
  "SOURCE_CONSTANT_DELTA",SOURCE_CONSTANT_DELTA;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE CONSTANTS VERIFIED] %s\n%!" name) source_constants_theorems;;
