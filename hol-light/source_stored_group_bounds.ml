(* Actual executed group crests use precisely the stored normalized field
   domains under arbitrary primitive candidate tuples. Both the universe
   renaming and the group permutation are derived from source syntax. *)
open Con_leche;;
open Source_group_image_frame;;
open Source_stored_canonical_telescope;;
open Source_stored_canonical_domains;;
open Source_stored_frame_bounds;;
open Source_field_bounds_transport;;
let SOURCE_LFP_GROUP_CTOR_BOUNDS = prove
 (`!S D cv cval env us ds grp hi rho X m j fs nf crest phi w.
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
   source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpNames D) /\ source_nameNodup(source_lfpLparams D) /\
   LENGTH(source_lfpLparams D)=LENGTH(cv_lparams cv) /\ LENGTH us=LENGTH(source_lfpLparams D) /\
   LENGTH ds=LENGTH(source_lfpParams D) /\
   (!c. MEM c(MAP FST grp) <=> MEM c(source_lfpNames D)) /\
   ALL(\e. source_fvarRange e<=hi /\ source_bvarBound e=0)ds /\
   source_nestCrest(MAP FST grp)us ds(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)
    (source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
   source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho) /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X /\
   source_nthOption(source_lfpFields D m)j=SOME fs ==>
   (source_fieldBounds S cval env phi
     (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)
     w(source_readCtorFields(hi+LENGTH grp)nf crest) <=>
    source_fieldBounds S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
     (Level_substFn phi(source_lfpLparams D)us)
     (source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X)w fs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]
    SOURCE_LFP_CTOR_CANON_TELESCOPE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `canon:kexpr`(X_CHOOSE_THEN `cfs:kexpr list`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cv:constant_val`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `MAP FST(grp:(kname#kexpr)list)`;`us:klevel list`;`ds:kexpr list`;
    `source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp`;
    `canon:kexpr`;`nf:num`;`cfs:kexpr list`;`body:kexpr`;`phi:kname->num`;`hi+LENGTH(grp:(kname#kexpr)list)`;
    `source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds rho)X grp)rho`;
    `source_dropFrame hi rho`;`w:num`]SOURCE_LFP_CANONICAL_FRAME_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_MAP;SOURCE_ENUMERATED_GROUP_HOLES_SHAPE;LE_REFL;ALL_APPEND] THEN
    ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `actual:kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `actual:kexpr=crest` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `source_keyImageFrame S cval env phi(hi+LENGTH grp)
    (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)
    (APPEND ds(source_reorderedHoles(source_lfpNames D)(MAP FST grp)
      (source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp)))(source_dropFrame hi rho)=
    source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GROUP_KEY_IMAGE_FRAME THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;`canon:kexpr`;
    `Level_substFn phi(source_lfpLparams D)us`;`source_groupKeyFrame S cval env phi hi ds rho`;`X:num->V`;`fs:kexpr list`]
    SOURCE_LFP_CTOR_CANON_FIELDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SOURCE_FIELDS_EQUAL_BOUNDS) THEN
  DISCH_THEN(MP_TAC o SPEC `w:num`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `LENGTH(ds:kexpr list)=LENGTH(source_lfpParams D)`]) THEN
  ASM_MESON_TAC[]);;
let source_stored_group_bounds_theorems=[
 "SOURCE_LFP_GROUP_CTOR_BOUNDS",SOURCE_LFP_GROUP_CTOR_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP BOUNDS VERIFIED] %s\n%!" name)source_stored_group_bounds_theorems;;
