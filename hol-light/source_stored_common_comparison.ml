(* Actual parameter comparison is exact at the stored common telescope.
   Its grading comes from the retained former declaration, including
   dependent proof-valued parameters. *)
open Con_leche;;
open Source_stored_index_equality;;
open Source_stored_lfp_state;;
open Source_semantic_services;;
let SOURCE_LFP_COMMON_PARAMETER_COMPARE = prove
 (`!S D env cval m n psi base phi rho r d Gamma xs ys.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_lfpFormerRecord S D env cval /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi base(source_lfpParams D)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)xs) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi base(source_lfpParams D)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)ys) /\
   GSat S cval env Gamma phi rho /\
   ALL(source_compareReady S cval env phi d Gamma rho)xs /\
   ALL(source_compareReady S cval env phi d Gamma rho)ys /\ source_defEqList r env d xs ys=INR T ==>
   MAP(\a. interp S cval env(source_readAt d a)phi rho)xs=MAP(\a. interp S cval env(source_readAt d a)phi rho)ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?cv caps. source_lfpFormerEntry D env m n cv caps`
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi base(source_lfpOwnParams D m)
      (MAP(\a. interp S cval env(source_readAt d a)phi rho)xs) /\
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi base(source_lfpOwnParams D m)
      (MAP(\a. interp S cval env(source_readAt d a)phi rho)ys)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_PARAMETER_COHERENCE];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve(source_lfpFrozenEnv D))(source_lfpOwnParams D m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_MK_PIS_RESOLVES];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env psi base(source_lfpOwnParams D m)
      (MAP(\a. interp S cval env(source_readAt d a)phi rho)xs) /\
    source_spineFit S cval env psi base(source_lfpOwnParams D m)
      (MAP(\a. interp S cval env(source_readAt d a)phi rho)ys)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL[`source_lfpOwnParams D m`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
        `cval:kname->(kname->num)->V`;`env:kenv`;`psi:kname->num`;`base:num->V`;
        `MAP(\a. interp S cval env(source_readAt d a)phi rho)xs`]SOURCE_RESOLVED_SPINE_FIT) THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL[`source_lfpOwnParams D m`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
        `cval:kname->(kname->num)->V`;`env:kenv`;`psi:kname->num`;`base:num->V`;
        `MAP(\a. interp S cval env(source_readAt d a)phi rho)ys`]SOURCE_RESOLVED_SPINE_FIT) THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_goodFields S cval env psi base(source_lfpOwnParams D m)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_TELESCOPE_FIELDS THEN
    EXISTS_TAC `source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv))` THEN
    SUBGOAL_THEN `source_mkPis(source_lfpOwnParams D m)(source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))=cv_type cv`
      SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
    SUBGOAL_THEN `source_exprParams(cv_lparams cv)(cv_type cv)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`n:kname`;`CIIndAll cv caps`;
      `psi:kname->num`;`base:num->V`;`MAP LParam(cv_lparams cv)`]GEM_TYPE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;toConstantVal;LENGTH_MAP];ALL_TAC] THEN
    ASM_SIMP_TAC[toConstantVal;SOURCE_EXPR_IDENTITY] THEN MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_GOOD_SPINE_WEAK_EQUAL THEN MAP_EVERY EXISTS_TAC[`source_lfpOwnParams D m`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`psi:kname->num`;`base:num->V`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_COMPARE_VALUES THEN EXISTS_TAC `Gamma:kexpr list` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_LIST_CALLS THEN EXISTS_TAC `r:source_calls` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CALLS_SOUND]);;
let source_stored_common_comparison_theorems=["SOURCE_LFP_COMMON_PARAMETER_COMPARE",SOURCE_LFP_COMMON_PARAMETER_COMPARE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED COMMON COMPARISON VERIFIED] %s\n%!" name)source_stored_common_comparison_theorems;;
