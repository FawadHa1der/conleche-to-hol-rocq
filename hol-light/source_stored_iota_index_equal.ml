(* The actual runtime index guard yields exact stored index values, with
   its no-index shortcut justified by the accepted index-telescope arity. *)
open Con_leche;;
open Source_stored_index_comparison;;
open Source_rule_split;;
let SOURCE_LFP_IOTA_INDEX_EQUAL = prove
 (`!S D env cval m n cv caps psi base values phi rho r d Gamma mI rp np ty margs residual idx.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi base(source_lfpOwnParams D m)values /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi(source_consValues values base)(source_lfpIndices D m)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_drop np(getAppArgs residual))) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi(source_consValues values base)(source_lfpIndices D m)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)idx) /\
   LENGTH(source_lfpIndices D m)=mI-rp /\ GSat S cval env Gamma phi rho /\
   source_iotaGood S cval env phi d Gamma rho residual /\ source_gradedTy S cval env phi rho(source_readAt d residual) /\
   ALL(source_compareReady S cval env phi d Gamma rho)idx /\
   source_piResidual margs ty=SOME residual /\ source_iotaIndexOk r env d mI rp np ty margs idx=INR T ==>
   MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_drop np(getAppArgs residual))=
    MAP(\a. interp S cval env(source_readAt d a)phi rho)idx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `mI:num=rp` THENL
   [SUBGOAL_THEN `LENGTH(source_lfpIndices D m)=0` ASSUME_TAC THENL [ASM_REWRITE_TAC[SUB_REFL];ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH(MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_drop np(getAppArgs residual)))=0 /\
      LENGTH(MAP(\a. interp S cval env(source_readAt d a)phi rho)idx)=0` MP_TAC THENL
     [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH];REWRITE_TAC[LENGTH_EQ_NIL] THEN MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_defEqList r env d(source_drop np(getAppArgs residual))idx=INR T` ASSUME_TAC THENL
   [UNDISCH_TAC `source_iotaIndexOk r env d (mI:num)(rp:num)np ty margs idx=INR T` THEN
    ASM_REWRITE_TAC[SOURCE_IOTA_INDEX_OK;SOURCE_RULE_DROP];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_LFP_FITTED_INDEX_COMPARE THEN
  MAP_EVERY EXISTS_TAC[`D:source_lfp_datum`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
    `psi:kname->num`;`base:num->V`;`values:V list`;`r:source_calls`;`Gamma:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ALL(source_compareReady S cval env phi d Gamma rho)(getAppArgs residual)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_COMPARE_ARGS THEN
    UNDISCH_TAC `source_iotaGood S cval env phi d Gamma rho residual` THEN
  UNDISCH_TAC `source_gradedTy S cval env phi rho(source_readAt d residual)` THEN
    REWRITE_TAC[SOURCE_IOTA_GOOD;SOURCE_GRADEDTY;SOURCE_COMPARE_READY] THEN MESON_TAC[];
    REWRITE_TAC[GSYM SOURCE_RULE_DROP] THEN ASM_MESON_TAC[SOURCE_COMPARE_TAKE_DROP]]);;
let source_stored_iota_index_equal_theorems=["SOURCE_LFP_IOTA_INDEX_EQUAL",SOURCE_LFP_IOTA_INDEX_EQUAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED IOTA INDEX EQUAL VERIFIED] %s\n%!" name)source_stored_iota_index_equal_theorems;;
