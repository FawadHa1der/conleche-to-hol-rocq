(* The actual head application's parameter values fit the recorded common
   telescope, and hence every member's original raw parameter telescope. *)
open Con_leche;;
open Source_stored_key_parameters;;
let SOURCE_LFP_NAMED_COMMON_FIT = prove
 (`!S D env cval m n cv caps phi rho us args rest base.
   SetTheory S /\ EnvModel_pred S env cval /\
   source_lfpFormerEntry D env m n cv caps /\
   source_lfpParameterCoherence S D /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH us=LENGTH(cv_lparams cv) /\ LENGTH args=LENGTH(source_lfpParams D) /\
   GradedDenoted S cval env(mkAppN(EConst n us)(APPEND args rest))phi rho /\
   ~(interp S cval env(mkAppN(EConst n us)(APPEND args rest))phi rho=st_pt S) ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(cv_lparams cv)us)
    base(source_lfpParams D)(MAP(\a. interp S cval env a phi rho)args)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_spineFit S cval env(Level_substFn phi(cv_lparams cv)us)
    base(source_lfpOwnParams D m)(MAP(\a. interp S cval env a phi rho)args)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
     `n:kname`;`us:klevel list`;`CIIndAll cv caps`;`source_lfpOwnParams D m`;
     `source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv))`;`args:kexpr list`;`rest:kexpr list`;
     `base:num->V`]SOURCE_NAMED_PARAMETER_FIT) THEN REWRITE_TAC[toConstantVal] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve(source_lfpFrozenEnv D))(source_lfpOwnParams D m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_MK_PIS_RESOLVES];ALL_TAC] THEN
  MP_TAC(SPECL[`source_lfpOwnParams D m`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`Level_substFn phi(cv_lparams cv)us`;`base:num->V`;
    `MAP(\a. interp S cval env a phi rho)(args:kexpr list)`]SOURCE_RESOLVED_SPINE_FIT) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_PARAMETER_COHERENCE]);;
let SOURCE_LFP_MEMBER_CURRENT_PARAMETERS = prove
 (`!S D env cval m n cv caps psi base values.
   source_lfpFormerEntry D env m n cv caps /\ source_lfpParameterCoherence S D /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi base(source_lfpParams D)values ==>
   source_spineFit S cval env psi base(source_lfpOwnParams D m)values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_constsResolve(source_lfpFrozenEnv D))(source_lfpOwnParams D m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_MK_PIS_RESOLVES];ALL_TAC] THEN
  MP_TAC(SPECL[`source_lfpOwnParams D m`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`psi:kname->num`;`base:num->V`;`values:V list`]
    SOURCE_RESOLVED_SPINE_FIT) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_PARAMETER_COHERENCE]);;
let source_stored_parameter_fits_theorems=[
 "SOURCE_LFP_NAMED_COMMON_FIT",SOURCE_LFP_NAMED_COMMON_FIT;
 "SOURCE_LFP_MEMBER_CURRENT_PARAMETERS",SOURCE_LFP_MEMBER_CURRENT_PARAMETERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED PARAMETER FITS VERIFIED] %s\n%!" name)source_stored_parameter_fits_theorems;;
