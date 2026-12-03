(* Frozen stored index fits resolve proof-point ambiguity in actual source
   comparisons. Good index domains follow from the declared former type. *)
open Con_leche;;
open Source_stored_lfp_signature;;
open Source_resolution_fields;;
open Source_stored_index_agreement;;
open Source_spine_weak_equal;;
open Source_telescope_context;;
open Source_recursor_major_grading;;
let SOURCE_LFP_INDEX_CURRENT_GOOD = prove
 (`!S D env cval m n cv caps phi base values.
   GradedEnvModel S env cval /\ source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi base(source_lfpOwnParams D m)values ==>
   source_goodFields S cval env phi(source_consValues values base)(source_lfpIndices D m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_constsResolve(source_lfpFrozenEnv D))(source_lfpOwnParams D m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_MK_PIS_RESOLVES];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env phi base(source_lfpOwnParams D m)values` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_lfpOwnParams D m`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
      `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`base:num->V`;`values:V list`]
      SOURCE_RESOLVED_SPINE_FIT) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_GOOD_FIELDS_FITTING_TAIL THEN EXISTS_TAC `source_lfpOwnParams D m` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_GRADED_TELESCOPE_FIELDS THEN EXISTS_TAC `ESort(source_formerSort cv)` THEN
  SUBGOAL_THEN `source_mkPis(APPEND(source_lfpOwnParams D m)(source_lfpIndices D m))(ESort(source_formerSort cv))=cv_type cv`
    SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_MK_PIS_APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `source_exprParams(cv_lparams cv)(cv_type cv)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`n:kname`;`CIIndAll cv caps`;
    `phi:kname->num`;`base:num->V`;`MAP LParam(cv_lparams cv)`]GEM_TYPE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;toConstantVal;LENGTH_MAP];ALL_TAC] THEN
  ASM_SIMP_TAC[toConstantVal;SOURCE_EXPR_IDENTITY] THEN MESON_TAC[]);;
let SOURCE_LFP_INDEX_WEAK_EQUAL = prove
 (`!S D env cval m n cv caps phi base values xs ys.
   SetTheory S /\ GradedEnvModel S env cval /\ source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi base(source_lfpOwnParams D m)values /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(source_consValues values base)(source_lfpIndices D m)xs /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(source_consValues values base)(source_lfpIndices D m)ys /\
   ALL2(source_weakEq S)xs ys ==> xs=ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_constsResolve(source_lfpFrozenEnv D))(source_lfpIndices D m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_MK_PIS_RESOLVES];ALL_TAC] THEN
  MP_TAC(SPECL[`source_lfpIndices D m`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues values base`;`xs:V list`]
    SOURCE_RESOLVED_SPINE_FIT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`source_lfpIndices D m`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues values base`;`ys:V list`]
    SOURCE_RESOLVED_SPINE_FIT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_GOOD_SPINE_WEAK_EQUAL THEN MAP_EVERY EXISTS_TAC[`source_lfpIndices D m`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues values base`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_LFP_INDEX_CURRENT_GOOD THEN MAP_EVERY EXISTS_TAC[`n:kname`;`cv:constant_val`;`caps:ind_caps`] THEN
  ASM_REWRITE_TAC[]);;
let source_stored_index_equality_theorems=["SOURCE_LFP_INDEX_CURRENT_GOOD",SOURCE_LFP_INDEX_CURRENT_GOOD;
 "SOURCE_LFP_INDEX_WEAK_EQUAL",SOURCE_LFP_INDEX_WEAK_EQUAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED INDEX EQUALITY VERIFIED] %s\n%!" name)source_stored_index_equality_theorems;;
