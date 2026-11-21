(* Every fitted stored index/major input has the actual selected motive's
   result universe, including Prop, without a recursive graph assumption. *)
open Con_leche;;
open Source_stored_generated_inputs;;
open Source_motive_reading_values;;
open Source_major_reading_bounds;;
let SOURCE_STORED_MOTIVE_BOUND = prove
 (`!S g c fvs major D m cv caps cval env phi rho prefix slot indices v.
   let cls=source_getDefault(source_genClasses g)c source_defaultMajor in
   let levels=Level_substFn phi(cv_lparams cv)(source_majorLevels cls) in
   let values=MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))(source_majorArgs cls) in
   let params=source_consValues values(\i. st_empty S) in
   SetTheory S /\ source_generationReady g /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   source_lfpFormerEntry D env m(source_majorInd cls)cv caps /\
   source_lfpFormerValues S D env cval /\ source_lfpParameterCoherence S D /\
   source_nthOption(source_lfpNames D)m=SOME(source_majorInd cls) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH(source_majorLevels cls)=LENGTH(cv_lparams cv) /\
   source_getDefault(source_genFormerTys g)c(EBVar 0)=source_instantiateLevels(cv_lparams cv)(source_majorLevels cls)(cv_type cv) /\
   LENGTH(source_majorArgs cls)=LENGTH(source_lfpParams D) /\
   source_majorNumIndices cls=LENGTH(source_lfpIndices D m) /\
   source_lfpParamSat S D levels params /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)levels params(source_lfpIndices D m)indices /\
   st_mem S v(st_app S(source_lfpCarrier S D levels params m)(source_tupW S(source_lfpIndexLevel D levels m)indices)) ==>
   st_mem S(spine_apps S
    (interp S cval env(source_readAt(LENGTH(source_genPrefix g))(source_motVar g c))phi(source_consValues prefix rho))
    (APPEND indices[v]))(st_typeU S(Level_eval phi(source_genElim g)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`source_consValues prefix rho`,`rho:num->V`])
    (fst(strip_forall(concl SOURCE_STORED_GENERATED_INPUTS))))SOURCE_STORED_GENERATED_INPUTS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`slot:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`]SOURCE_READY_SELECTED_MOTIVE_READING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`slot:num`;`fvs:kexpr list`;`major:kexpr`]
    SOURCE_READY_SELECTED_MAJOR_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[SPINE_APPS_APPEND;spine_apps] THEN
  MATCH_MP_TAC SOURCE_GENERATED_MOTIVE_MEMBER_READING THEN
  MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`;`source_consValues prefix rho`;
    `c:num`;`LENGTH(source_genPrefix g)`;`fvs:kexpr list`;`major:kexpr`;`ty:kexpr`] THEN
  ASM_REWRITE_TAC[]);;
let source_stored_motive_bound_theorems=["SOURCE_STORED_MOTIVE_BOUND",SOURCE_STORED_MOTIVE_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED MOTIVE BOUND VERIFIED] %s\n%!" name)source_stored_motive_bound_theorems;;
