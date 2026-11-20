(* Actual transformed parameter comparison expressions are well bound
   and leaf-graded in the concretely constructed full-former context. *)
open Con_leche;;
open Source_target_parameter_bindings;;
open Source_target_parameter_reading;;
let SOURCE_TARGET_PARAMETER_GOOD = prove
 (`!S cval env phi rho pfvs cvs ks e.
   GradedEnvModel S env cval /\ source_boundVariables pfvs /\
   GSat S cval env(source_variableContext pfvs)phi rho /\
   ALL(\cv. cv_lparams cv=ks /\ source_closedWithParams ks(cv_type cv) /\
     ?caps. Env_find env(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   source_fvarRange e<=LENGTH pfvs /\ source_bvarBound e=0 ==>
   GSat S cval env(source_variableContext(APPEND pfvs(source_targetHoles(MAP cv_type cvs)(LENGTH pfvs))))phi(source_consValues(source_targetFormerValues S cval env phi(MAP LParam ks)(MAP cv_name cvs))rho) /\
   source_iotaGood S cval env phi(LENGTH(pfvs:kexpr list)+LENGTH(cvs:constant_val list))(source_variableContext(APPEND pfvs(source_targetHoles(MAP cv_type cvs)(LENGTH pfvs))))(source_consValues(source_targetFormerValues S cval env phi(MAP LParam ks)(MAP cv_name cvs))rho)(source_targetAbs(MAP cv_name cvs)(MAP LParam ks)(source_targetHoles(MAP cv_type cvs)(LENGTH pfvs))(source_targetCanonParams pfvs e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GSat S cval env(source_variableContext(APPEND pfvs(source_targetHoles(MAP cv_type cvs)(LENGTH pfvs))))phi(source_consValues(source_targetFormerValues S cval env phi(MAP LParam ks)(MAP cv_name cvs))rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_TARGET_FORMER_CONTEXT THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`pfvs:kexpr list`;`MAP cv_type cvs`;`MAP cv_name cvs`;`MAP LParam ks`;`e:kexpr`]
    SOURCE_TARGET_PARAMETER_BINDINGS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL_MAP;o_DEF] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  REWRITE_TAC[LENGTH_MAP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_exactBindings(LENGTH(pfvs:kexpr list)+LENGTH(cvs:constant_val list))(source_variableContext(APPEND pfvs(source_targetHoles(MAP cv_type cvs)(LENGTH pfvs))))(source_targetAbs(MAP cv_name cvs)(MAP LParam ks)(source_targetHoles(MAP cv_type cvs)(LENGTH pfvs))(source_targetCanonParams pfvs e))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`APPEND pfvs(source_targetHoles(MAP cv_type cvs)(LENGTH pfvs))`;`source_targetAbs(MAP cv_name cvs)(MAP LParam ks)(source_targetHoles(MAP cv_type cvs)(LENGTH pfvs))(source_targetCanonParams pfvs e)`]SOURCE_VARIABLE_EXACT_BINDINGS) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;SOURCE_TARGET_HOLES_LENGTH;LENGTH_MAP];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_IOTA_GOOD] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`LENGTH(pfvs:kexpr list)+LENGTH(cvs:constant_val list)`;
      `source_variableContext(APPEND pfvs(source_targetHoles(MAP cv_type cvs)(LENGTH pfvs)))`;`source_targetAbs(MAP cv_name cvs)(MAP LParam ks)(source_targetHoles(MAP cv_type cvs)(LENGTH pfvs))(source_targetCanonParams pfvs e)`]SOURCE_EXACT_BINDINGS_CONTEXT) THEN
    ASM_REWRITE_TAC[SOURCE_VARIABLE_CONTEXT_LENGTH;LENGTH_APPEND;SOURCE_TARGET_HOLES_LENGTH;LENGTH_MAP;SOURCE_CTXOK] THEN MESON_TAC[];
    MATCH_MP_TAC SOURCE_EXACT_BINDINGS_LEAVES THEN
    EXISTS_TAC `source_variableContext(APPEND pfvs(source_targetHoles(MAP cv_type cvs)(LENGTH pfvs)))` THEN ASM_REWRITE_TAC[]]);;
let source_target_parameter_good_theorems=["SOURCE_TARGET_PARAMETER_GOOD",SOURCE_TARGET_PARAMETER_GOOD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TARGET PARAMETER GOOD VERIFIED] %s\n%!" name)source_target_parameter_good_theorems;;
