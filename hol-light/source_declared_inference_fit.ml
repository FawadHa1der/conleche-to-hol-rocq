(* Instantiated declared types provide their own closed semantic context.
   Actual full-prefix inference then fits the original raw parameter tower,
   with no nonpoint application premise. *)
open Con_leche;;
open Source_inferred_spine_fit;;
open Source_literal_spine_fit;;
open Source_universe_telescope;;
open Source_raw_field_base;;
open Graded_kernel;;
let SOURCE_DECLARED_TYPE_CONTEXT = prove
 (`!S cval env phi d Gamma rho n ci us.
   GradedEnvModel S env cval /\ Env_find env n=SOME ci /\
   source_closedWithParams(cv_lparams(toConstantVal ci))(cv_type(toConstantVal ci)) /\
   LENGTH us=LENGTH(cv_lparams(toConstantVal ci)) /\ LENGTH Gamma=d ==>
   source_iotaGood S cval env phi d Gamma rho
    (source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))) /\
   GradedDenoted S cval env(source_readAt d
    (source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))))phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))=0 /\
    source_bvarBound(source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))=0`
   STRIP_ASSUME_TAC THENL [MATCH_MP_TAC SOURCE_INSTANTIATE_CLOSED THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_IOTA_GOOD] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[SOURCE_CTXOKS;SOURCE_LEAVESGR;SOURCE_ZERO_RANGE_LEAVES;MEM]];ALL_TAC] THEN
  SUBGOAL_THEN `source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))=
    instL(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INSTANTIATE_LEVELS_LEGACY THEN ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSE_NO_FVARS] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`n:kname`;`ci:constant_info`;
    `phi:kname->num`;`rho:num->V`;`us:klevel list`]GEM_TYPE) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_DECLARED_INFERENCE_SPINE_FIT = prove
 (`!S cval mode env phi d Gamma rho n ci us fs body args out tail.
   GradedEnvModel S env cval /\
   (!fuel. source_callsSound S cval env phi(source_pureKnot mode fuel)) /\
   Env_find env n=SOME ci /\
   source_closedWithParams(cv_lparams(toConstantVal ci))(cv_type(toConstantVal ci)) /\
   LENGTH us=LENGTH(cv_lparams(toConstantVal ci)) /\
   cv_type(toConstantVal ci)=source_mkPis fs body /\ LENGTH args=LENGTH fs /\
   source_instPisWith args(source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))=SOME tail /\
   source_spineInferred mode env d(mkAppN(EConst n us)args)out /\
   LENGTH Gamma=d /\ GSat S cval env Gamma phi rho /\
   ALL(source_iotaGood S cval env phi d Gamma rho)args ==>
   source_spineFit S cval env(Level_substFn phi(cv_lparams(toConstantVal ci))us)rho fs
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)args)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_iotaGood S cval env phi d Gamma rho
    (source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))) /\
    GradedDenoted S cval env(source_readAt d
    (source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))))phi rho`
   STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_DECLARED_TYPE_CONTEXT THEN EXISTS_TAC `n:kname` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_iotaFit args S cval env phi d rho
    (source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NAMED_INFERENCE_FIT THEN
    MAP_EVERY EXISTS_TAC[`mode:source_mode`;`Gamma:kexpr list`;`n:kname`;`out:kexpr`;`tail:kexpr`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_teleArity(LENGTH(args:kexpr list))
    (source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_LEVELS_MK_PIS] THEN
    MP_TAC(SPECL[`MAP(source_instantiateLevels(cv_lparams(toConstantVal ci))us)(fs:kexpr list)`;
      `source_instantiateLevels(cv_lparams(toConstantVal ci))us body`]SOURCE_MK_PIS_TELE_ARITY) THEN
    REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `?rest. teleFit S cval env phi rho(source_readAt d
    (source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))))
     (MAP(\a. interp S cval env(source_readAt d a)phi rho)args)rest`
   (X_CHOOSE_TAC `rest:V`) THENL
   [MATCH_MP_TAC SOURCE_IOTA_FIT_TELEFIT THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_IOTA_GOOD;ALL_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d(source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))=
    instL(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_fvarRange(source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))=0`
     ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INSTANTIATE_CLOSED];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSE_NO_FVARS] THEN
    MATCH_MP_TAC SOURCE_INSTANTIATE_LEVELS_LEGACY THEN ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_TELEFIT_LITERAL_SPINE THEN MAP_EVERY EXISTS_TAC[`body:kexpr`;`rest:V`] THEN
  ASM_REWRITE_TAC[LENGTH_MAP] THEN
  UNDISCH_TAC `teleFit S cval env phi rho(source_readAt d
    (source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))))
     (MAP(\a. interp S cval env(source_readAt d a)phi rho)(args:kexpr list))rest` THEN
  ASM_REWRITE_TAC[SOURCE_TELEFIT_LEVELS]);;
let SOURCE_CLOSED_LITERAL_SPINE_BASE = prove
 (`!fs body S cval env phi rho base values.
   source_fvarRange(source_mkPis fs body)=0 /\ source_bvarBound(source_mkPis fs body)=0 /\
   source_spineFit S cval env phi rho fs values ==>
   source_spineFit S cval env phi base fs values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fs:kexpr list`;`0`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`rho:num->V`;`base:num->V`]SOURCE_RAW_FIELDS_AGREE) THEN
  REWRITE_TAC[LT] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SOURCE_MK_PIS_FIELD_BOUNDS THEN EXISTS_TAC `body:kexpr` THEN ASM_REWRITE_TAC[LE_0];
    DISCH_THEN(MP_TAC o SPEC `values:V list`) THEN ASM_REWRITE_TAC[]]);;
let source_declared_inference_fit_theorems=[
 "SOURCE_DECLARED_TYPE_CONTEXT",SOURCE_DECLARED_TYPE_CONTEXT;
 "SOURCE_DECLARED_INFERENCE_SPINE_FIT",SOURCE_DECLARED_INFERENCE_SPINE_FIT;
 "SOURCE_CLOSED_LITERAL_SPINE_BASE",SOURCE_CLOSED_LITERAL_SPINE_BASE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE DECLARED INFERENCE FIT VERIFIED] %s\n%!" name)source_declared_inference_fit_theorems;;
