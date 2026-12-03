(* The actual checked residual type determines its complete stored index
   fit. Its parameter frame is the executed constructor's own argument prefix. *)
open Con_leche;;
open Source_stored_named_fit;;
open Source_stored_lfp_state;;
open Source_stored_ctor_return_arities;;
open Source_checked_fired_return;;
open Source_projected_member_metadata;;
open Source_nat_reduction;;
open Source_rule_split;;
let SOURCE_LFP_RESIDUAL_INDEX_FIT = prove
 (`!S D env cval m n former caps phi rho us residual d values base.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpFormerEntry D env m n former caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH us=LENGTH(cv_lparams former) /\ getAppFn residual=EConst n us /\
   LENGTH(getAppArgs residual)=LENGTH(source_lfpParams D)+LENGTH(source_lfpIndices D m) /\
   source_gradedTy S cval env phi rho(source_readAt d residual) /\
   MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_take(LENGTH(source_lfpParams D))(getAppArgs residual))=values ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(cv_lparams former)us)
    (source_consValues values base)(source_lfpIndices D m)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_drop(LENGTH(source_lfpParams D))(getAppArgs residual)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `mkAppN(EConst n us)(APPEND(source_take(LENGTH(source_lfpParams D))(getAppArgs residual))
    (source_drop(LENGTH(source_lfpParams D))(getAppArgs residual)))=residual` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_TAKE_DROP] THEN ASM_MESON_TAC[MKAPPN_GETAPP];ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S cval env(source_readAt d residual)phi rho /\
    ~(interp S cval env(source_readAt d residual)phi rho=st_pt S)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_GRADEDTY;ST_ISTY_NE_PT];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;
    `former:constant_val`;`caps:ind_caps`;`phi:kname->num`;`rho:num->V`;`us:klevel list`;
    `MAP(source_readAt d)(source_take(LENGTH(source_lfpParams D))(getAppArgs residual))`;
    `MAP(source_readAt d)(source_drop(LENGTH(source_lfpParams D))(getAppArgs residual))`;`base:num->V`]
    SOURCE_LFP_NAMED_FULL_FIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_MAP] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL[`getAppArgs residual`;`LENGTH(source_lfpParams D)`]SOURCE_TAKE_LENGTH_EQ) THEN ASM_REWRITE_TAC[LE_ADD];
      ASM_REWRITE_TAC[SOURCE_DROP_LENGTH;ADD_SUB2];
      UNDISCH_TAC `GradedDenoted S cval env(source_readAt d residual)phi rho` THEN
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GSYM(ASSUME `mkAppN(EConst n us)(APPEND(source_take(LENGTH(source_lfpParams D))(getAppArgs residual))(source_drop(LENGTH(source_lfpParams D))(getAppArgs residual)))=residual`)] THEN
      REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN;MAP_APPEND];
      UNDISCH_TAC `~(interp S cval env(source_readAt d residual)phi rho=st_pt S)` THEN
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GSYM(ASSUME `mkAppN(EConst n us)(APPEND(source_take(LENGTH(source_lfpParams D))(getAppArgs residual))(source_drop(LENGTH(source_lfpParams D))(getAppArgs residual)))=residual`)] THEN
      REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN;MAP_APPEND]];
    REWRITE_TAC[GSYM MAP_o;o_DEF] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;
let SOURCE_LFP_CHECKED_RESIDUAL_INDEX_FIT = prove
 (`!S D env cval m cv nf phi rho us margs residual d base.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpFormerRecord S D env cval /\
   source_lfpCtorReturnArity D m cv nf /\ source_lfpCtorRawSyntax cv /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH us=LENGTH(source_lfpLparams D) /\
   LENGTH margs=LENGTH(source_lfpParams D)+nf /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)margs /\
   source_piResidual margs(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME residual /\
   source_gradedTy S cval env phi rho(source_readAt d residual) ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_take(LENGTH(source_lfpParams D))margs))base)
    (source_lfpIndices D m)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_drop(LENGTH(source_lfpParams D))(getAppArgs residual)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_lfpCtorReturnArity D m cv nf`) THEN REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_ARITY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `support:kenv`(X_CHOOSE_THEN `name:kname` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)m=SOME name` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FIND_INDEX_NTH];ALL_TAC] THEN
  SUBGOAL_THEN `?former caps. source_lfpFormerEntry D env m name former caps`
    (X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX];ALL_TAC] THEN
  SUBGOAL_THEN `cv_lparams former=source_lfpLparams D` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_LEVEL_PARAMS_LOOKUP THEN MAP_EVERY EXISTS_TAC[`env:kenv`;`m:num`;`name:kname`;`caps:ind_caps`] THEN
    ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  MP_TAC(SPECL[`support:kenv`;`name:kname`;`LENGTH(source_lfpParams D)`;`LENGTH(source_lfpIndices D m)`;
    `cv:constant_val`;`nf:num`;`us:klevel list`;`margs:kexpr list`;`residual:kexpr`;`d:num`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_CHECKED_FIRED_RETURN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX];STRIP_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`name:kname`;
    `former:constant_val`;`caps:ind_caps`;`phi:kname->num`;`rho:num->V`;`us:klevel list`;`residual:kexpr`;`d:num`;
    `MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_take(LENGTH(source_lfpParams D))margs)`;`base:num->V`]
    SOURCE_LFP_RESIDUAL_INDEX_FIT) THEN ASM_REWRITE_TAC[]);;
let source_residual_stored_index_fit_theorems=[
 "SOURCE_LFP_RESIDUAL_INDEX_FIT",SOURCE_LFP_RESIDUAL_INDEX_FIT;
 "SOURCE_LFP_CHECKED_RESIDUAL_INDEX_FIT",SOURCE_LFP_CHECKED_RESIDUAL_INDEX_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESIDUAL STORED INDEX FIT VERIFIED] %s\n%!" name)source_residual_stored_index_fit_theorems;;
