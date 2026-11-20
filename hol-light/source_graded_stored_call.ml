(* The actual graded recursive motive application supplies all three stored
   obligations: frozen parameter fit, frozen index fit, and carrier membership. *)
open Con_leche;;
open Source_prefix_call_fit;;
open Source_recursor_typed_carrier;;
let SOURCE_GRADED_CALL_STORED_FITS = prove
 (`!g c s fvs major S cval env phi rho prefix extra indices value D m cv caps.
   let base=source_consValues prefix rho in
   let target=source_consValues extra base in
   let depth=LENGTH(source_genPrefix g)+LENGTH extra in
   let iv=MAP(\a. interp S cval env(source_readAt depth a)phi target)indices in
   let v=interp S cval env(source_readAt depth value)phi target in
   let levels=Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)) in
   let pv=MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi base)
     (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) in
   SetTheory S /\ EnvModel_pred S env cval /\ source_generationReady g /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   source_goodFields S cval env phi rho(source_readFields 0(source_genPrefix g)) /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   LENGTH indices=LENGTH fvs /\
   source_gradedTy S cval env phi target(source_readAt depth(mkAppN(source_motVar g c)(APPEND indices[value]))) /\
   source_lfpFormerEntry D env m(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))cv caps /\
   source_lfpFormerValues S D env cval /\
   source_nthOption(source_lfpNames D)m=SOME(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH(cv_lparams cv) /\
   source_getDefault(source_genFormerTys g)c(EBVar 0)=source_instantiateLevels(cv_lparams cv)
     (source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))(cv_type cv) /\
   LENGTH(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH(source_lfpParams D) /\
   source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)=LENGTH(source_lfpIndices D m) ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)levels(\i. st_empty S)(source_lfpOwnParams D m)pv /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)levels(source_consValues pv(\i. st_empty S))
    (source_lfpIndices D m)iv /\
   st_mem S v(st_app S(source_lfpCarrier S D levels(source_consValues pv(\i. st_empty S))m)
    (source_tupW S(source_lfpIndexLevel D levels m)iv))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`s:num`;`fvs:kexpr list`;`major:kexpr`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`;`extra:V list`;
    `indices:kexpr list`;`value:kexpr`]SOURCE_PREFIX_MOTIVE_CALL_FIT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_GENERATED_STORED_PARAMETER_FIT THEN
    MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`major:kexpr`;
      `MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH(extra:V list))a)phi
       (source_consValues extra(source_consValues prefix rho)))(indices:kexpr list)`;`caps:ind_caps`] THEN
    ASM_REWRITE_TAC[LENGTH_MAP] THEN ASM_MESON_TAC[SOURCE_GRADEDTY;ST_ISTY_NE_PT];
    MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`fvs:kexpr list`;`major:kexpr`;`D:source_lfp_datum`;`m:num`;
      `source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)`;`cv:constant_val`;`caps:ind_caps`;
      `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues(prefix:V list)rho`;
      `\i:num. st_empty S`;`MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH(extra:V list))a)phi
       (source_consValues extra(source_consValues prefix rho)))(indices:kexpr list)`]SOURCE_GENERATED_STORED_INDEX_FIT) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_TYPED_GENERATED_CARRIER_MEMBER THEN
    MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`major:kexpr`;`caps:ind_caps`] THEN
    ASM_REWRITE_TAC[LENGTH_MAP] THEN ASM_MESON_TAC[SOURCE_GRADEDTY]]);;
let source_graded_stored_call_theorems=["SOURCE_GRADED_CALL_STORED_FITS",SOURCE_GRADED_CALL_STORED_FITS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GRADED STORED CALL VERIFIED] %s\n%!" name)source_graded_stored_call_theorems;;
