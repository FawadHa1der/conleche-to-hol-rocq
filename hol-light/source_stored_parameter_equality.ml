(* Persisted raw parameter syntax and named declaration typing discharge
   proof-point ambiguity in actual recursive-class parameter comparisons. *)
open Con_leche;;
open Source_target_class_weak;;
open Source_stored_lfp_signature;;
open Source_resolution_fields;;
open Source_stored_index_agreement;;
open Source_spine_weak_equal;;
open Source_telescope_context;;
let SOURCE_LFP_PARAMETER_CURRENT_GOOD = prove
 (`!S D env cval m n cv caps phi rho.
   GradedEnvModel S env cval /\ source_lfpFormerEntry D env m n cv caps ==>
   source_goodFields S cval env phi rho(source_lfpOwnParams D m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_CLOSED_WITH_PARAMS] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_GRADED_TELESCOPE_FIELDS THEN
  EXISTS_TAC `source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv))` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`n:kname`;`CIIndAll cv caps`;
    `phi:kname->num`;`rho:num->V`;`MAP LParam(cv_lparams cv)`]GEM_TYPE) THEN
  ASM_SIMP_TAC[toConstantVal;LENGTH_MAP;SOURCE_EXPR_IDENTITY] THEN MESON_TAC[]);;
let SOURCE_LFP_PARAMETER_WEAK_EQUAL = prove
 (`!S D env cval m n cv caps phi rho xs ys.
   SetTheory S /\ GradedEnvModel S env cval /\ source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi rho(source_lfpOwnParams D m)xs /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi rho(source_lfpOwnParams D m)ys /\
   ALL2(source_weakEq S)xs ys ==> xs=ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_constsResolve(source_lfpFrozenEnv D))(source_lfpOwnParams D m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_MK_PIS_RESOLVES];ALL_TAC] THEN
  MP_TAC(SPECL[`source_lfpOwnParams D m`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]SOURCE_RESOLVED_SPINE_FIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`source_lfpOwnParams D m`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`ys:V list`]SOURCE_RESOLVED_SPINE_FIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_GOOD_SPINE_WEAK_EQUAL THEN MAP_EVERY EXISTS_TAC[`source_lfpOwnParams D m`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_LFP_PARAMETER_CURRENT_GOOD THEN MAP_EVERY EXISTS_TAC[`n:kname`;`cv:constant_val`;`caps:ind_caps`] THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_TARGET_CLASS_PARAMETER_EQUAL = prove
 (`!S cval env phi r rho p pfvs cvs us xs ls ys D m n cv caps psi base.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\ source_boundVariables pfvs /\
   GSat S cval env(source_variableContext pfvs)phi rho /\ source_memberNames p=MAP cv_name cvs /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
     ?caps. Env_find env(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   source_targetClassMatch r env p(MAP cv_type cvs)pfvs us xs ls ys=INR T /\
   source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi base(source_lfpOwnParams D m)
    (MAP(\a. interp S cval env(source_readAt(LENGTH pfvs)a)phi rho)xs) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi base(source_lfpOwnParams D m)
    (MAP(\a. interp S cval env(source_readAt(LENGTH pfvs)a)phi rho)ys) ==>
   MAP(\a. interp S cval env(source_readAt(LENGTH pfvs)a)phi rho)xs=
    MAP(\a. interp S cval env(source_readAt(LENGTH pfvs)a)phi rho)ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `rho:num->V`;`p:source_block_shape`;`pfvs:kexpr list`;`cvs:constant_val list`;`us:klevel list`;`xs:kexpr list`;
    `ls:klevel list`;`ys:kexpr list`]SOURCE_TARGET_CLASS_WEAK) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_LFP_PARAMETER_WEAK_EQUAL THEN
  MAP_EVERY EXISTS_TAC[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;
    `cv:constant_val`;`caps:ind_caps`;`psi:kname->num`;`base:num->V`] THEN ASM_REWRITE_TAC[]);;
let source_stored_parameter_equality_theorems=[
 "SOURCE_LFP_PARAMETER_CURRENT_GOOD",SOURCE_LFP_PARAMETER_CURRENT_GOOD;
 "SOURCE_LFP_PARAMETER_WEAK_EQUAL",SOURCE_LFP_PARAMETER_WEAK_EQUAL;
 "SOURCE_TARGET_CLASS_PARAMETER_EQUAL",SOURCE_TARGET_CLASS_PARAMETER_EQUAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED PARAMETER EQUALITY VERIFIED] %s\n%!" name)source_stored_parameter_equality_theorems;;
