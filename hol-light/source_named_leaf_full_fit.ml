(* A graded normalized named leaf supplies its own frozen parameter and
   index fits at any lower valuation base. No fit is inferred from its
   inhabitant, so proof-irrelevant applications are covered as well. *)
open Con_leche;;
open Source_stored_named_fit;;
open Source_stored_lfp_signature;;
open Source_stored_lfp_state;;
open Source_type_context;;
open Source_nat_reduction;;
open Source_former_parameters;;
let SOURCE_NAMED_LEAF_FULL_FIT = prove
 (`!S D env cval m n cv caps phi rho us leaf np d base.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpFormerRecord S D env cval /\
   source_nthOption(source_lfpNames D)m=SOME n /\ source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH us=LENGTH(cv_lparams cv) /\ np=LENGTH(source_lfpParams D) /\
   getAppFn leaf=EConst n us /\ LENGTH(getAppArgs leaf)=np+LENGTH(source_lfpIndices D m) /\
   source_framedTypeAt S cval env phi rho d leaf ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)base
    (source_lfpOwnParams D m)(MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_take np(getAppArgs leaf))) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_take np(getAppArgs leaf)))base)
    (source_lfpIndices D m)(MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_drop np(getAppArgs leaf)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `mkAppN(EConst n us)(APPEND(source_take np(getAppArgs leaf))(source_drop np(getAppArgs leaf)))=leaf`
   ASSUME_TAC THENL [REWRITE_TAC[SOURCE_TAKE_DROP] THEN ASM_MESON_TAC[MKAPPN_GETAPP];ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S cval env(source_readAt d leaf)phi rho /\
    ~(interp S cval env(source_readAt d leaf)phi rho=st_pt S)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE;SOURCE_GRADEDTY;ST_ISTY_NE_PT];ALL_TAC] THEN
  SUBGOAL_THEN `cv_lparams cv=source_lfpLparams D` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_LEVEL_PARAMS_LOOKUP THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`m:num`;`n:kname`;`caps:ind_caps`] THEN
    ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d leaf=mkAppN(EConst n us)
    (APPEND(MAP(source_readAt d)(source_take np(getAppArgs leaf)))(MAP(source_readAt d)(source_drop np(getAppArgs leaf))))`
   ASSUME_TAC THENL
   [GEN_REWRITE_TAC(LAND_CONV o RAND_CONV)[GSYM(ASSUME
     `mkAppN(EConst n us)(APPEND(source_take np(getAppArgs leaf))(source_drop np(getAppArgs leaf)))=leaf`)] THEN
    REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN;MAP_APPEND];ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;
   `cv:constant_val`;`caps:ind_caps`;`phi:kname->num`;`rho:num->V`;`us:klevel list`;
   `MAP(source_readAt d)(source_take np(getAppArgs leaf))`;`MAP(source_readAt d)(source_drop np(getAppArgs leaf))`;
   `base:num->V`]SOURCE_LFP_NAMED_FULL_FIT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REWRITE_TAC[LENGTH_MAP] THEN TRANS_TAC EQ_TRANS `np:num` THEN CONJ_TAC THENL
       [MATCH_MP_TAC SOURCE_TAKE_LENGTH_EQ THEN ASM_REWRITE_TAC[LE_ADD];FIRST_ASSUM ACCEPT_TAC];
      ASM_REWRITE_TAC[LENGTH_MAP;SOURCE_DROP_LENGTH;ADD_SUB2];
      REWRITE_TAC[GSYM(ASSUME `source_readAt d leaf=mkAppN(EConst n us)
       (APPEND(MAP(source_readAt d)(source_take np(getAppArgs leaf)))(MAP(source_readAt d)(source_drop np(getAppArgs leaf))))`)] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GSYM(ASSUME `source_readAt d leaf=mkAppN(EConst n us)
       (APPEND(MAP(source_readAt d)(source_take np(getAppArgs leaf)))(MAP(source_readAt d)(source_drop np(getAppArgs leaf))))`)] THEN
      FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[GSYM MAP_o;o_DEF;ASSUME `cv_lparams cv=source_lfpLparams D`]]);;
let source_named_leaf_full_fit_theorems=["SOURCE_NAMED_LEAF_FULL_FIT",SOURCE_NAMED_LEAF_FULL_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NAMED LEAF FULL FIT VERIFIED] %s\n%!" name)source_named_leaf_full_fit_theorems;;
