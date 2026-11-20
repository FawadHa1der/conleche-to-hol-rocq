(* Successful targetClassMatch has the expected semantic parameter
   equality, with the proof-point qualification retained until its fitted
   parameter telescope is used. *)
open Con_leche;;
open Source_target_parameter_weak;;
let SOURCE_TARGET_CHECKS_WEAK = prove
 (`!xs ys S cval env phi r rho pfvs cvs ks.
   GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\ source_boundVariables pfvs /\
   GSat S cval env(source_variableContext pfvs)phi rho /\
   ALL(\cv. cv_lparams cv=ks /\ source_closedWithParams ks(cv_type cv) /\
     ?caps. Env_find env(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   ALL2(source_targetParameterCheck r env(LENGTH(pfvs:kexpr list)+LENGTH(cvs:constant_val list))(source_targetAbs(MAP cv_name cvs)(MAP LParam ks)(source_targetHoles(MAP cv_type cvs)(LENGTH pfvs)))pfvs)xs ys ==>
   ALL2(source_weakEq S)(MAP(\a. interp S cval env(source_readAt(LENGTH pfvs)a)phi rho)xs)
    (MAP(\a. interp S cval env(source_readAt(LENGTH pfvs)a)phi rho)ys)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:kexpr list`(cases "list")) THEN REWRITE_TAC[ALL2;MAP] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:kexpr list`(cases "list")) THEN
  REWRITE_TAC[ALL2;MAP] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_TARGET_PARAMETER_WEAK THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`cvs:constant_val list`;`ks:kname list`] THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`cvs:constant_val list`;`ks:kname list`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_TARGET_CLASS_WEAK = prove
 (`!S cval env phi r rho p pfvs cvs us xs ls ys.
   GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\ source_boundVariables pfvs /\
   GSat S cval env(source_variableContext pfvs)phi rho /\ source_memberNames p=MAP cv_name cvs /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
     ?caps. Env_find env(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   source_targetClassMatch r env p(MAP cv_type cvs)pfvs us xs ls ys=INR T ==>
   uc_equivList us ls=SOME T /\
   ALL2(source_weakEq S)(MAP(\a. interp S cval env(source_readAt(LENGTH pfvs)a)phi rho)xs)
    (MAP(\a. interp S cval env(source_readAt(LENGTH pfvs)a)phi rho)ys)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`MAP cv_type cvs`;`pfvs:kexpr list`;
    `us:klevel list`;`xs:kexpr list`;`ls:klevel list`;`ys:kexpr list`]SOURCE_TARGET_CLASS_CHECKS) THEN
  ASM_REWRITE_TAC[LENGTH_MAP] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_TARGET_CHECKS_WEAK THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`cvs:constant_val list`;`source_blockLps p`] THEN
  ASM_REWRITE_TAC[]);;
let source_target_class_weak_theorems=[
 "SOURCE_TARGET_CHECKS_WEAK",SOURCE_TARGET_CHECKS_WEAK;
 "SOURCE_TARGET_CLASS_WEAK",SOURCE_TARGET_CLASS_WEAK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TARGET CLASS WEAK VERIFIED] %s\n%!" name)source_target_class_weak_theorems;;
