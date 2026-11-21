(* K.52's executed full inference supplies the stored common parameter fit.
   Proof-valued parameters and empty index domains require no special case. *)
open Con_leche;;
open Source_declared_inference_fit;;
open Source_stored_parameter_fits;;
open Source_stored_lfp_parameters;;
let SOURCE_LFP_INFERRED_PARAMETER_FIT = prove
 (`!S D cval env phi mode d Gamma rho base m n cv caps us args out tail.
   GradedEnvModel S env cval /\
   (!fuel. source_callsSound S cval env phi(source_pureKnot mode fuel)) /\
   source_lfpFormerEntry D env m n cv caps /\ source_lfpParameterCoherence S D /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH us=LENGTH(cv_lparams cv) /\ LENGTH args=LENGTH(source_lfpParams D) /\
   source_instPisWith args(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME tail /\
   source_spineInferred mode env d(mkAppN(EConst n us)args)out /\
   LENGTH Gamma=d /\ GSat S cval env Gamma phi rho /\
   ALL(source_iotaGood S cval env phi d Gamma rho)args ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (Level_substFn phi(cv_lparams cv)us)base(source_lfpParams D)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)args)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_spineFit S cval env(Level_substFn phi(cv_lparams cv)us)rho(source_lfpOwnParams D m)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)args)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`mode:source_mode`;`env:kenv`;`phi:kname->num`;
      `d:num`;`Gamma:kexpr list`;`rho:num->V`;`n:kname`;`CIIndAll cv caps`;`us:klevel list`;
      `source_lfpOwnParams D m`;`source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv))`;
      `args:kexpr list`;`out:kexpr`;`tail:kexpr`]SOURCE_DECLARED_INFERENCE_SPINE_FIT) THEN
    REWRITE_TAC[toConstantVal] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env(Level_substFn phi(cv_lparams cv)us)base(source_lfpOwnParams D m)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)args)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_LITERAL_SPINE_BASE THEN
    MAP_EVERY EXISTS_TAC[`source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv))`;`rho:num->V`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve(source_lfpFrozenEnv D))(source_lfpOwnParams D m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_MK_PIS_RESOLVES];ALL_TAC] THEN
  MP_TAC(SPECL[`source_lfpOwnParams D m`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`Level_substFn phi(cv_lparams cv)us`;`base:num->V`;
    `MAP(\a. interp S cval env(source_readAt d a)phi rho)(args:kexpr list)`]SOURCE_RESOLVED_SPINE_FIT) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_PARAMETER_COHERENCE]);;
let SOURCE_LFP_INFERRED_PARAMETER_SAT = prove
 (`!S D cval env phi mode d Gamma rho base m n cv caps us args out tail.
   GradedEnvModel S env cval /\
   (!fuel. source_callsSound S cval env phi(source_pureKnot mode fuel)) /\
   source_lfpFormerEntry D env m n cv caps /\ source_lfpParameterCoherence S D /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH us=LENGTH(cv_lparams cv) /\ LENGTH args=LENGTH(source_lfpParams D) /\
   source_instPisWith args(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME tail /\
   source_spineInferred mode env d(mkAppN(EConst n us)args)out /\
   LENGTH Gamma=d /\ GSat S cval env Gamma phi rho /\
   ALL(source_iotaGood S cval env phi d Gamma rho)args ==>
   source_lfpParamSat S D(Level_substFn phi(cv_lparams cv)us)
    (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)base)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_LFP_PARAMS_FITTED THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`mode:source_mode`;`d:num`;`Gamma:kexpr list`;`rho:num->V`;`base:num->V`;
    `m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`us:klevel list`;`args:kexpr list`;
    `out:kexpr`;`tail:kexpr`]SOURCE_LFP_INFERRED_PARAMETER_FIT) THEN ASM_REWRITE_TAC[]);;
let source_inferred_key_parameters_theorems=[
 "SOURCE_LFP_INFERRED_PARAMETER_FIT",SOURCE_LFP_INFERRED_PARAMETER_FIT;
 "SOURCE_LFP_INFERRED_PARAMETER_SAT",SOURCE_LFP_INFERRED_PARAMETER_SAT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INFERRED KEY PARAMETERS VERIFIED] %s\n%!" name)source_inferred_key_parameters_theorems;;
