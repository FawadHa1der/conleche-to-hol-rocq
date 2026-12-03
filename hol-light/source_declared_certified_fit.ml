(* The actual full iota argument certificates fit the original declared
   telescope, including point-valued constructor applications. *)
open Con_leche;;
open Source_declared_inference_fit;;
let SOURCE_DECLARED_CERTIFIED_SPINE_FIT = prove
 (`!S cval r env phi d Gamma rho n ci us fs body args.
   GradedEnvModel S env cval /\
   source_callsSound S cval env phi r /\
   Env_find env n=SOME ci /\
   source_closedWithParams(cv_lparams(toConstantVal ci))(cv_type(toConstantVal ci)) /\
   LENGTH us=LENGTH(cv_lparams(toConstantVal ci)) /\
   cv_type(toConstantVal ci)=source_mkPis fs body /\ LENGTH args=LENGTH fs /\
   source_iotaCertsFull args r env d(source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))=INR T /\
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
   [MATCH_MP_TAC SOURCE_IOTA_CERTIFIED_FIT THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`Gamma:kexpr list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CALLS_SOUND];ALL_TAC] THEN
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
let source_declared_certified_fit_theorems=["SOURCE_DECLARED_CERTIFIED_SPINE_FIT",SOURCE_DECLARED_CERTIFIED_SPINE_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE DECLARED CERTIFIED FIT VERIFIED] %s\n%!" name)source_declared_certified_fit_theorems;;
