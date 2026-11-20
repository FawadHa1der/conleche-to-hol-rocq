(* Grading commutes with actual raw parameter substitution when the
   substituted expressions carry the checked source grading. *)
open Con_leche;;
open Source_result_parameter_values;;
open Source_result_parameter_syntax;;
open Graded_context;;
let SOURCE_SPECIALIZED_RESULT_GRADING = prove
 (`!args e d S cval env phi rho xs.
   source_fvarRange e<=d /\ source_bvarBound e<=LENGTH args+LENGTH xs /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)args ==>
   (GradedDenoted S cval env(source_closeN d(LENGTH xs)(source_specializeResult args(LENGTH xs)e))phi(source_consValues xs rho) <=>
   GradedDenoted S cval env(source_closeN d(LENGTH args+LENGTH xs)e)phi
    (source_consValues xs(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)rho)))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_SPECIALIZE_RESULT;LENGTH;ADD_CLAUSES;MAP;SOURCE_CONS_VALUES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;LENGTH;ADD_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(source_inst1 h(LENGTH(t:kexpr list)+LENGTH(xs:V list))e)<=d /\
    source_bvarBound(source_inst1 h(LENGTH(t:kexpr list)+LENGTH(xs:V list))e)<=LENGTH t+LENGTH xs` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_RANGE_INSTANTIATE_BOUND THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_BOUND_INSTANTIATE THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1 h(LENGTH(t:kexpr list)+LENGTH(xs:V list))e`;`d:num`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_SPECIALIZE_RESULT;MAP;SOURCE_CONS_VALUES;LENGTH;ADD_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`e:kexpr`;`h:kexpr`;`d:num`;`LENGTH(t:kexpr list)+LENGTH(xs:V list)`]SOURCE_CLOSE_INSTANTIATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN
  SUBGOAL_THEN `shiftE(LENGTH(t:kexpr list)+LENGTH(xs:V list))0
    (source_consValues xs(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)t)rho))=rho` SUBST1_TAC THENL
   [MP_TAC(SPECL[`MAP(\a. interp S cval env(source_readAt d a)phi rho)(t:kexpr list)`;`xs:V list`;`rho:num->V`]
     SOURCE_SHIFT_PARAMETER_FIELDS) THEN REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S cval env(source_readAt d h)phi
   (shiftE(LENGTH(t:kexpr list)+LENGTH(xs:V list))0
    (source_consValues xs(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)t)rho)))`
   ASSUME_TAC THENL
   [MP_TAC(SPECL[`MAP(\a. interp S cval env(source_readAt d a)phi rho)(t:kexpr list)`;`xs:V list`;`rho:num->V`]
     SOURCE_SHIFT_PARAMETER_FIELDS) THEN REWRITE_TAC[LENGTH_MAP] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[GRADED_INST] THEN
  SUBGOAL_THEN `shiftE(LENGTH(t:kexpr list)+LENGTH(xs:V list))0
    (source_consValues xs(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)t)rho))=rho` SUBST1_TAC THENL
   [MP_TAC(SPECL[`MAP(\a. interp S cval env(source_readAt d a)phi rho)(t:kexpr list)`;`xs:V list`;`rho:num->V`]
     SOURCE_SHIFT_PARAMETER_FIELDS) THEN REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `instE(interp S cval env(source_readAt d h)phi rho)(LENGTH(t:kexpr list)+LENGTH(xs:V list))
    (source_consValues xs(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)t)rho))=
    source_consValues xs(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)t)
      (vpush(interp S cval env(source_readAt d h)phi rho)rho))` SUBST1_TAC THENL
   [MP_TAC(SPECL[`MAP(\a. interp S cval env(source_readAt d a)phi rho)(t:kexpr list)`;`xs:V list`;
     `interp S cval env(source_readAt d h)phi rho`;`rho:num->V`]SOURCE_INSERT_PARAMETER_FIELDS) THEN
    REWRITE_TAC[LENGTH_MAP];REWRITE_TAC[]]);;
let source_parameter_result_grading_theorems=[
 "SOURCE_SPECIALIZED_RESULT_GRADING",SOURCE_SPECIALIZED_RESULT_GRADING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PARAMETER RESULT GRADING VERIFIED] %s\n%!" name)source_parameter_result_grading_theorems;;
