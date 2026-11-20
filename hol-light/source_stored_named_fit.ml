(* The actual graded, nonpoint named application determines both raw
   parameter and index fits in the frozen stored interpretation. *)
open Con_leche;;
open Source_named_parameter_fit;;
open Source_stored_lfp_signature;;
open Source_stored_index_agreement;;
open Source_rule_prefix_fit;;
open Source_resolution_fields;;
let SOURCE_LFP_NAMED_FULL_FIT = prove
 (`!S D env cval m n cv caps phi rho us args indices base.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH us=LENGTH(cv_lparams cv) /\ LENGTH args=LENGTH(source_lfpParams D) /\ LENGTH indices=LENGTH(source_lfpIndices D m) /\
   GradedDenoted S cval env(mkAppN(EConst n us)(APPEND args indices))phi rho /\
   ~(interp S cval env(mkAppN(EConst n us)(APPEND args indices))phi rho=st_pt S) ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(cv_lparams cv)us)base
    (source_lfpOwnParams D m)(MAP(\a. interp S cval env a phi rho)args) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(cv_lparams cv)us)
    (source_consValues(MAP(\a. interp S cval env a phi rho)args)base)(source_lfpIndices D m)(MAP(\a. interp S cval env a phi rho)indices)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `cv_type cv=source_mkPis(APPEND(source_lfpOwnParams D m)(source_lfpIndices D m))(ESort(source_formerSort cv)) /\
   LENGTH(source_lfpOwnParams D m)=LENGTH(source_lfpParams D) /\ Env_find env n=SOME(CIIndAll cv caps)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_MK_PIS_APPEND];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
   `n:kname`;`us:klevel list`;`CIIndAll cv caps`;`APPEND(source_lfpOwnParams D m)(source_lfpIndices D m)`;
   `ESort(source_formerSort cv)`;`APPEND(args:kexpr list)indices`;`[]:kexpr list`;`base:num->V`]SOURCE_NAMED_PARAMETER_FIT) THEN
  ASM_REWRITE_TAC[APPEND_NIL;toConstantVal;LENGTH_APPEND] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ALL(source_constsResolve(source_lfpFrozenEnv D))(APPEND(source_lfpOwnParams D m)(source_lfpIndices D m))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_MK_PIS_RESOLVES];ALL_TAC] THEN
  MP_TAC(SPECL[`APPEND(source_lfpOwnParams D m)(source_lfpIndices D m)`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`Level_substFn phi(cv_lparams cv)us`;`base:num->V`;
   `MAP(\a. interp S cval env a phi rho)(APPEND(args:kexpr list)indices)`]SOURCE_RESOLVED_SPINE_FIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(MAP(\a. interp S cval env a phi rho)(args:kexpr list))=LENGTH(source_lfpOwnParams D m)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  MP_TAC(SPECL[`source_lfpOwnParams D m`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;`Level_substFn phi(cv_lparams cv)us`;`base:num->V`;
   `source_lfpIndices D m`;`MAP(\a. interp S cval env a phi rho)(args:kexpr list)`;
   `MAP(\a. interp S cval env a phi rho)(indices:kexpr list)`]SOURCE_SPINE_FIT_APPEND) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[MAP_APPEND]);;
let source_stored_named_fit_theorems=["SOURCE_LFP_NAMED_FULL_FIT",SOURCE_LFP_NAMED_FULL_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED NAMED FIT VERIFIED] %s\n%!" name)source_stored_named_fit_theorems;;
