(* Actual graded named applications supply the common stored parameter
   context at the source key frame. Frozen name coverage transports the
   raw domains; no semantic parameter-satisfaction premise is added. *)
open Con_leche;;
open Source_named_parameter_fit;;
open Source_stored_index_agreement;;
open Source_resolution_fields;;
open Source_stored_group_relation;;
let SOURCE_LFP_NAMED_PARAMETER_SAT = prove
 (`!S D env cval m n cv caps phi rho us args rest base.
   SetTheory S /\ EnvModel_pred S env cval /\
   source_lfpFormerEntry D env m n cv caps /\
   source_lfpParameterCoherence S D /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH us=LENGTH(cv_lparams cv) /\ LENGTH args=LENGTH(source_lfpParams D) /\
   GradedDenoted S cval env(mkAppN(EConst n us)(APPEND args rest))phi rho /\
   ~(interp S cval env(mkAppN(EConst n us)(APPEND args rest))phi rho=st_pt S) ==>
   source_lfpParamSat S D(Level_substFn phi(cv_lparams cv)us)
    (source_consValues(MAP(\a. interp S cval env a phi rho)args)base)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_LFP_MEMBER_PARAMETER_SAT THEN MAP_EVERY EXISTS_TAC[`m:num`;`n:kname`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ALL(source_constsResolve(source_lfpFrozenEnv D))(source_lfpOwnParams D m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_MK_PIS_RESOLVES];ALL_TAC] THEN
  MP_TAC(SPECL[`source_lfpOwnParams D m`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`Level_substFn phi(cv_lparams cv)us`;`base:num->V`;
    `MAP(\a. interp S cval env a phi rho)(args:kexpr list)`]SOURCE_RESOLVED_SPINE_FIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `n:kname`;`us:klevel list`;`CIIndAll cv caps`;`source_lfpOwnParams D m`;
    `source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv))`;
    `args:kexpr list`;`rest:kexpr list`;`base:num->V`]SOURCE_NAMED_PARAMETER_FIT) THEN
  REWRITE_TAC[toConstantVal] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY]);;
let SOURCE_LFP_KEY_PARAMETER_SAT = prove
 (`!S D env cval m n cv caps phi rho us ds rest hi.
   SetTheory S /\ EnvModel_pred S env cval /\
   source_lfpFormerEntry D env m n cv caps /\
   source_lfpParameterCoherence S D /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH us=LENGTH(cv_lparams cv) /\ LENGTH ds=LENGTH(source_lfpParams D) /\
   GradedDenoted S cval env(mkAppN(EConst n us)(APPEND(MAP(source_readAt hi)ds)rest))phi rho /\
   ~(interp S cval env(mkAppN(EConst n us)(APPEND(MAP(source_readAt hi)ds)rest))phi rho=st_pt S) ==>
   source_lfpParamSat S D(Level_substFn phi(cv_lparams cv)us)(source_groupKeyFrame S cval env phi hi ds rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
    `m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`phi:kname->num`;`rho:num->V`;
    `us:klevel list`;`MAP(source_readAt hi)(ds:kexpr list)`;`rest:kexpr list`;`source_dropFrame hi rho`]
    SOURCE_LFP_NAMED_PARAMETER_SAT) THEN
  ASM_REWRITE_TAC[LENGTH_MAP;GSYM MAP_o;o_DEF;GSYM SOURCE_GROUP_KEY_FRAME]);;
let source_stored_key_parameters_theorems=[
 "SOURCE_LFP_NAMED_PARAMETER_SAT",SOURCE_LFP_NAMED_PARAMETER_SAT;
 "SOURCE_LFP_KEY_PARAMETER_SAT",SOURCE_LFP_KEY_PARAMETER_SAT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED KEY PARAMETERS VERIFIED] %s\n%!" name)source_stored_key_parameters_theorems;;
