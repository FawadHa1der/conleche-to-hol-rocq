(* Actual accepted block metadata and a fitted generated prefix construct
   the frozen parameter fit at the declared valuation. No parameter-fit or
   restored-frame callback is supplied. *)
open Con_leche;;
open Source_block_telescope;;
open Source_constants;;
open Source_recursive_frame_shift;;
open Source_fitted_actual_parameter_prefix;;
open Source_fitted_actual_pass_parameter_shape;;
open Source_fitted_actual_root_hpredecessor;;
open Source_eta_names_block;;
open Source_generation_parameter_closure;;
open Source_former_positions;;
open Source_recorded_lfp_data;;
open Source_stored_lfp_state;;
open Source_stored_lfp_signature;;
open Source_stored_lfp_data;;
open Source_stored_index_agreement;;
open Source_container_instance_telescope;;
open Source_resolution_fields;;
open Source_ctor_field_levels;;
open Source_self_levels;;
open Source_projected_values;;
open Source_recorded_major_levels;;
let source_actual_pass_parameter_fit_trace label goal =
 Printf.printf "[ACTUAL PASS PARAMETER FIT STEP] %s\n%!" label; ALL_TAC goal;;
let source_actual_pass_parameter_fit_accept goal =
 try FIRST_ASSUM ACCEPT_TAC goal with Failure msg ->
  Printf.printf "[ACTUAL PASS PARAMETER FIT RESIDUAL] %s\n%!" (string_of_term(snd goal));failwith msg;;
let SOURCE_ACTUAL_PASS_FITTED_PARAMETERS = prove
 (`!S priorval fe r p isRec q ctx holes iws outs D next genEnv phi g prefix baseRho.
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
    (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) /\
   D=source_recordedLfpData S priorval(source_flattenEnv fe)ctx iws(source_passShape q)outs /\
   source_generationReady g /\ source_genParams g=source_ctxParams ctx /\ source_boundVariables(source_ctxParams ctx) /\
   source_lfpFormerRecord S D genEnv next /\
   source_retainedNames priorval(source_flattenEnv fe)next genEnv /\
   source_spineFit S next genEnv phi baseRho(source_readFields 0(source_genPrefix g))prefix ==>
   LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))
    (source_dropFrame(LENGTH(source_genPrefix g))(source_consValues prefix baseRho))(source_lfpParams D)
    (MAP(\a. interp S next genEnv(source_readAt(LENGTH(source_genPrefix g))a)phi
     (source_consValues prefix baseRho))(source_ctxParams ctx)) /\
   source_lfpParamSat S D(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))
    (source_consValues(MAP(\a. interp S next genEnv(source_readAt(LENGTH(source_genPrefix g))a)phi
      (source_consValues prefix baseRho))(source_ctxParams ctx))
      (source_dropFrame(LENGTH(source_genPrefix g))(source_consValues prefix baseRho))) /\
   source_lfpLevel D(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))=
    Level_eval phi(source_ctxSort ctx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  source_actual_pass_parameter_fit_trace "generated-prefix" THEN
  MP_TAC(source_actual_root_hpred_spec SOURCE_ACTUAL_PARAMETER_PREFIX_FIT
   ["cval",`next:kname->(kname->num)->V`;"env",`genEnv:kenv`;"rho",`baseRho:num->V`;"vars",`source_ctxParams ctx`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_actual_pass_parameter_fit_accept;STRIP_TAC] THEN
  SUBGOAL_THEN `source_dropFrame(LENGTH(source_genPrefix g))(source_consValues prefix baseRho)=baseRho` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `LENGTH(prefix:V list)=LENGTH(source_genPrefix g)`);SOURCE_DROP_FRAME_CONS];ALL_TAC] THEN
  source_actual_pass_parameter_fit_trace "accepted-shape" THEN
  MP_TAC(source_actual_root_hpred_spec SOURCE_ACTUAL_PASS_PARAMETER_SHAPE []) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_actual_pass_parameter_fit_accept;DISCH_TAC] THEN
  SUBGOAL_THEN `source_readFields 0(MAP source_fvarTypeD(source_ctxParams ctx))=source_lfpParams D` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  source_actual_pass_parameter_fit_trace "actual-first" THEN
  MP_TAC(source_actual_root_hpred_spec SOURCE_BLOCK_PASS_CTOR_RUN []) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(X_CHOOSE_THEN `env:kenv` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `source_blockNestCtx(source_passShape q)(source_passFormers q)(Env_find env)=INR(ctx,holes)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(source_actual_root_hpred_spec SOURCE_BLOCK_NEST_PARAMS_RUN
   ["p",`source_passShape q`;"cvs",`source_passFormers q`;"find",`Env_find env`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(X_CHOOSE_THEN `first:constant_val`
   (X_CHOOSE_THEN `vars:kexpr list`(X_CHOOSE_THEN `tail:kexpr` STRIP_ASSUME_TAC)))] THEN
  MP_TAC(source_actual_root_hpred_spec SOURCE_ACCEPTED_CONTEXT_POSITION
   ["env",`source_flattenEnv fe`;"out",`env:kenv`;"cvs",`source_passFormers q`;"p1",`source_passShape q`;
    "hs",`holes:kexpr list`;"j",`0`;"cv",`first:constant_val`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_actual_pass_parameter_fit_accept;STRIP_TAC] THEN
  SUBGOAL_THEN `source_lfpNames D=source_ctxNames ctx /\ source_lfpLparams D=source_ctxLps ctx /\
    source_lfpOwnParams D 0=source_lfpParams D /\ source_lfpFrozenValues D=priorval /\ source_lfpFrozenEnv D=source_flattenEnv fe`
    STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_NAMES;SOURCE_LFP_LPARAMS;
     SOURCE_LFP_OWNPARAMS;SOURCE_LFP_PARAMS;SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)0=SOME(EL 0(source_ctxNames ctx))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  source_actual_pass_parameter_fit_trace "native-entry" THEN
  SUBGOAL_THEN `?cv caps. source_lfpFormerEntry D genEnv 0(EL 0(source_ctxNames ctx))cv caps /\
    cv_lparams cv=source_lfpLparams D` (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX;SOURCE_LFP_FORMER_ENTRY;SOURCE_LFP_LEVEL_PARAMS_LOOKUP];ALL_TAC] THEN
  source_actual_pass_parameter_fit_trace "level-identity" THEN
  SUBGOAL_THEN `source_lfpLevel D(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))=
    Level_eval phi(source_ctxSort ctx)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`D:source_lfp_datum`;`genEnv:kenv`;`0`;`EL 0(source_ctxNames ctx)`;
     `cv:constant_val`;`caps:ind_caps`;`phi:kname->num`]SOURCE_FORMER_ENTRY_LEVEL_IDENTITY) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_LEVEL;SOURCE_LFP_SORT;SOURCE_LFP_LPARAMS]];ALL_TAC] THEN
  MP_TAC(ASSUME `source_lfpFormerEntry D genEnv 0(EL 0(source_ctxNames ctx))cv caps`) THEN
  REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY] THEN STRIP_TAC THEN
  source_actual_pass_parameter_fit_trace "parameter-support" THEN
  SUBGOAL_THEN `ALL(source_exprParams(source_lfpLparams D))(source_lfpParams D)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_closedWithParams(cv_lparams cv)(cv_type cv)`) THEN
    REWRITE_TAC[GSYM(ASSUME `source_mkPis(source_lfpOwnParams D 0)
     (source_mkPis(source_lfpIndices D 0)(ESort(source_formerSort cv)))=cv_type cv`)] THEN
    ASM_REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS;SOURCE_MK_PIS_PARAMS] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve(source_lfpFrozenEnv D))(source_lfpParams D)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_constsResolve(source_lfpFrozenEnv D)(cv_type cv)`) THEN
    REWRITE_TAC[GSYM(ASSUME `source_mkPis(source_lfpOwnParams D 0)
     (source_mkPis(source_lfpIndices D 0)(ESort(source_formerSort cv)))=cv_type cv`)] THEN
    ASM_REWRITE_TAC[SOURCE_MK_PIS_RESOLVES] THEN MESON_TAC[];ALL_TAC] THEN
  source_actual_pass_parameter_fit_trace "frozen-fit" THEN
  SUBGOAL_THEN `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi baseRho(source_lfpParams D)
    (source_take(LENGTH(source_ctxParams ctx))prefix)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_lfpParams D`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
     `next:kname->(kname->num)->V`;`genEnv:kenv`;`phi:kname->num`;`baseRho:num->V`;
     `source_take(LENGTH(source_ctxParams ctx))(prefix:V list)`]SOURCE_RESOLVED_SPINE_FIT) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC[];FIRST_ASSUM ACCEPT_TAC];ASM_MESON_TAC[]];ALL_TAC] THEN
  source_actual_pass_parameter_fit_trace "declared-fit" THEN
  SUBGOAL_THEN `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))baseRho(source_lfpParams D)
    (source_take(LENGTH(source_ctxParams ctx))prefix)` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_instantiateLevels(source_lfpLparams D)(MAP LParam(source_lfpLparams D))=(\e:kexpr. e)` ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM;SOURCE_INSTANTIATE_SELF];ALL_TAC] THEN
    MP_TAC(SPECL[`source_lfpParams D`;`source_lfpLparams D`;`MAP LParam(source_lfpLparams D)`;
     `S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;`phi:kname->num`;`baseRho:num->V`;
     `source_take(LENGTH(source_ctxParams ctx))(prefix:V list)`]SOURCE_FIELDS_SPINE_LEVELS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH_MAP];ASM_REWRITE_TAC[MAP_ID] THEN ASM_MESON_TAC[]];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ASSUME `source_dropFrame(LENGTH(source_genPrefix g))(source_consValues prefix baseRho)=baseRho`;
     ASSUME `MAP(\a. interp S next genEnv(source_readAt(LENGTH(source_genPrefix g))a)phi
      (source_consValues prefix baseRho))(source_ctxParams ctx)=source_take(LENGTH(source_ctxParams ctx))prefix`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SOURCE_LFP_PARAMS_FITTED THEN
    REWRITE_TAC[ASSUME `source_dropFrame(LENGTH(source_genPrefix g))(source_consValues prefix baseRho)=baseRho`;
     ASSUME `MAP(\a. interp S next genEnv(source_readAt(LENGTH(source_genPrefix g))a)phi
      (source_consValues prefix baseRho))(source_ctxParams ctx)=source_take(LENGTH(source_ctxParams ctx))prefix`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;
let source_fitted_actual_pass_parameter_fit_theorems=[
 "SOURCE_ACTUAL_PASS_FITTED_PARAMETERS",SOURCE_ACTUAL_PASS_FITTED_PARAMETERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED ACTUAL PASS PARAMETER FIT VERIFIED] %s\n%!" name)source_fitted_actual_pass_parameter_fit_theorems;;
