(* Actual group result indices read exactly the persisted raw return row.
   Member-head shape, group permutation, universe renaming, and frozen name
   transport are all supplied by checked source data and proved maps. *)
open Con_leche;;
open Source_frame_crest_results;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_results;;
open Source_stored_canonical_telescope;;
open Source_stored_frame_fields;;
open Source_group_image_frame;;
open Source_retained_ctor_readings;;
open Source_ctor_level_renaming;;
let SOURCE_LFP_GROUP_CTOR_RESULTS = prove
 (`!S D cv cval env us ds grp hi rho X m j nf crest phi xs.
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
   source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
   source_lfpCtorReturnGuard D m cv nf /\ source_lfpCtorResult D m j cv nf /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpNames D) /\ source_nameNodup(source_lfpLparams D) /\
   LENGTH us=LENGTH(source_lfpLparams D) /\ LENGTH ds=LENGTH(source_lfpParams D) /\
   (!c. MEM c(MAP FST grp) <=> MEM c(source_lfpNames D)) /\
   ALL(\e. source_fvarRange e<=hi /\ source_bvarBound e=0)ds /\
   source_nestCrest(MAP FST grp)us ds(source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp)
    (source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\ LENGTH(xs:V list)=nf ==>
   MAP(\a. interp S cval env a phi
     (source_consValues xs(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
       (source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)))
     (source_readCtorResults(hi+LENGTH grp)nf crest)=
   MAP(\a. interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)a(Level_substFn phi(source_lfpLparams D)us)
     (source_consValues xs(source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)
       (source_groupKeyFrame S cval env phi hi ds rho)X)))(source_getDefault(source_lfpResults D m)j[])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `cv_lparams cv=source_lfpLparams D /\ source_closedWithParams(cv_lparams cv)(cv_type cv)`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_RETURN_GUARD;SOURCE_LFP_CTOR_RAW_SYNTAX];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]
    SOURCE_LFP_CTOR_CANON_TELESCOPE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `canon:kexpr`(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`m:num`;`cv:constant_val`;`nf:num`;`canon:kexpr`;`fs:kexpr list`;`body:kexpr`]
    SOURCE_LFP_CTOR_RETURN_GUARD_HEAD) THEN ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_instantiateLevels(source_lfpLparams D)us
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=
    source_instantiateLevels(cv_lparams cv)us(cv_type cv)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTOR_LEVEL_REINSTANTIATE THEN ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  MP_TAC(SPECL[`source_lfpNames D`;`source_lfpLparams D`;`us:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`;`hi:num`;
    `source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv)`;
    `canon:kexpr`;`nf:num`;`fs:kexpr list`;`body:kexpr`;`m:num`;`ESort LZero`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`hi+LENGTH(grp:(kname#kexpr)list)`;
    `source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds rho)X grp)rho`;`source_dropFrame hi rho`;`xs:V list`]
    SOURCE_FRAME_CREST_RESULTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_RENAMED_CTOR_CLOSED THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[];
      ASM_MESON_TAC[SOURCE_LFP_CTOR_UNIFORM];
      ASM_MESON_TAC[ALL_MEM];
      ASM_MESON_TAC[SOURCE_LFP_MEMBERS]];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `actual:kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `actual:kexpr=crest` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `source_keyImageFrame S cval env phi(hi+LENGTH grp)
    (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)
    (APPEND ds(source_reorderedHoles(source_lfpNames D)(MAP FST grp)
      (source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp)))(source_dropFrame hi rho)=
    source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GROUP_KEY_IMAGE_FRAME THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_getDefault(source_lfpResults D m)j[]=
    source_readCtorResults(LENGTH(source_lfpParams D)+source_lfpMembers D)nf canon` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CTOR_RESULT_CANONICAL THEN EXISTS_TAC `cv:constant_val` THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `Level_substFn phi(source_lfpLparams D)us`;
    `source_consValues xs(source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X)`;
    `LENGTH(source_lfpParams D)+source_lfpMembers D`;`nf:num`;`canon:kexpr`]
    SOURCE_RETAINED_CTOR_INDEX_VALUES) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_CTOR_CANONICAL_SUPPORT];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_LFP_MEMBERS]) THEN ASM_REWRITE_TAC[SOURCE_LFP_MEMBERS]);;
let source_stored_group_result_transfer_theorems=["SOURCE_LFP_GROUP_CTOR_RESULTS",SOURCE_LFP_GROUP_CTOR_RESULTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP RESULT TRANSFER VERIFIED] %s\n%!" name)source_stored_group_result_transfer_theorems;;
