(* Full argument certificates from the executed iota guard construct the
   typed residual and its exact frozen index fit, including point majors. *)
open Con_leche;;
open Source_residual_stored_index_fit;;
open Source_fitted_residual_type;;
open Source_semantic_services;;
let SOURCE_CERTIFIED_STORED_INDEX_FIT = prove
 (`!S D env cval m cv nf phi rho us margs d Gamma r base.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_lfpFormerRecord S D env cval /\ source_lfpCtorReturnArity D m cv nf /\ source_lfpCtorRawSyntax cv /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH us=LENGTH(source_lfpLparams D) /\
   Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
   LENGTH margs=LENGTH(source_lfpParams D)+nf /\ LENGTH Gamma=d /\ GSat S cval env Gamma phi rho /\
   ALL(source_iotaGood S cval env phi d Gamma rho)margs /\
   source_iotaCertsFull margs r env d(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=INR T ==>
   ?residual. source_piResidual margs(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME residual /\
    source_iotaGood S cval env phi d Gamma rho residual /\ source_gradedTy S cval env phi rho(source_readAt d residual) /\
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_take(LENGTH(source_lfpParams D))margs))base)
     (source_lfpIndices D m)
     (MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_drop(LENGTH(source_lfpParams D))(getAppArgs residual)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `cv_lparams cv=source_lfpLparams D /\ source_closedWithParams(cv_lparams cv)(cv_type cv)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_RETURN_ARITY;SOURCE_LFP_CTOR_RAW_SYNTAX];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
    `Gamma:kexpr list`;`rho:num->V`;`r:source_calls`;`cv_name cv`;`CICtor cv(LENGTH(source_lfpParams D))nf`;
    `us:klevel list`;`margs:kexpr list`]SOURCE_DECLARED_CERTIFIED_RESIDUAL) THEN
  ANTS_TAC THENL [REWRITE_TAC[toConstantVal] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[toConstantVal] THEN DISCH_THEN(X_CHOOSE_THEN `residual:kexpr` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `residual:kexpr` THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC SOURCE_LFP_CHECKED_RESIDUAL_INDEX_FIT THEN
  MAP_EVERY EXISTS_TAC[`cv:constant_val`;`nf:num`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[GEM_LEGACY];
    UNDISCH_TAC `ALL(source_iotaGood S cval env phi d Gamma rho)margs` THEN
    REWRITE_TAC[GSYM ALL_MEM;SOURCE_IOTA_GOOD;SOURCE_FRAME] THEN BETA_TAC THEN MESON_TAC[SOURCE_WSCOPED_RANGE]]);;
let source_certified_stored_index_fit_theorems=["SOURCE_CERTIFIED_STORED_INDEX_FIT",SOURCE_CERTIFIED_STORED_INDEX_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CERTIFIED STORED INDEX FIT VERIFIED] %s\n%!" name)source_certified_stored_index_fit_theorems;;
