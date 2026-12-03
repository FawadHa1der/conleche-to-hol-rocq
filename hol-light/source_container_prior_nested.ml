(* Prior name resolution selects the actual stored group without demanding
   a core for newly introduced former declarations. *)
open Con_leche;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_state;;
open Source_stored_lfp_signature;;
open Source_stored_lfp_shape;;
open Source_stored_lfp_names;;

open Source_stored_prior_group;;
open Source_container_prior_group;;
open Source_target_major;;
open Source_container_lookup_scope;;
open Source_stored_prior_records;;
open Source_stored_nested_selection;;
open Source_group_former_lookup;;
open Source_stored_group_selection;;
open Source_stored_container_parameters;;
open Source_stored_key_pointfree;;
open Source_stored_ctor_syntax_state;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_results;;
open Source_stored_field_bounds_state;;
let SOURCE_CONTAINER_PRIOR_NESTED_SYNTAX = prove
 (`!S env cval blocks ctx n hi us ds ni ty grp np cs prior.
   source_lfpStoredRecords S env cval blocks /\ source_lfpPriorContainerCover prior env blocks /\
   source_lookupGrowth prior env /\ source_resolved prior n /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\ source_lfpFieldBoundCoverage S blocks /\
   source_ctxFind ctx=Env_find env /\ source_nestContainer ctx n=SOME(np,cs) /\ 0<np /\ LENGTH ds=np /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds(source_nestFrameMates ctx n)[(n,ty)]=INR grp ==>
   ?D. MEM D blocks /\ source_lfpFormerRecord S D env cval /\
    source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\
    source_lfpCtorSyntax D env /\ source_lfpCtorReturnGuards D env /\ source_lfpCtorResults D env /\
    source_lfpFieldBounds S D /\
    source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
    LENGTH ds=LENGTH(source_lfpParams D) /\
    (!name. MEM name(MAP FST grp) <=> MEM name(source_lfpNames D)) /\
    source_nthOption(source_lfpNames D)(source_lfpMember D n)=SOME n /\
    (!phi. source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us)=Level_eval phi(source_ctxSort ctx))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?cv caps. Env_find env n=SOME(CIIndAll cv caps)`
   (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_NEST_CONTAINER_FORMER_LOOKUP];ALL_TAC] THEN
  SUBGOAL_THEN `source_targetCtorsOf env n=SOME(np,cs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_CONTAINER_TARGET];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`prior:kenv`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `ctx:source_nest_ctx`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
    `ty:kexpr`;`grp:(kname#kexpr)list`;`np:num`;`cs:(constant_val#num)list`]SOURCE_LFP_CONTAINER_PRIOR_GROUP_SELECTED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\ source_lfpFormerSyntax D env /\ source_lfpLevelParams D env`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_SHAPE_COVERAGE;SOURCE_LFP_STORED_RECORDS;SOURCE_LFP_SUPPORTED_STATE;SOURCE_LFP_READING_STATE;
     SOURCE_LFP_CONSTRUCTOR_COVERAGE;SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  SUBGOAL_THEN `MEM n(MAP FST(grp:(kname#kexpr)list))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_nestFrameMates ctx n`;`ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
      `[(n:kname,ty:kexpr)]`;`grp:(kname#kexpr)list`]SOURCE_NEST_GROW_GROUP_NAMES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(fun th->REWRITE_TAC[th;MAP;FST;APPEND;MEM])];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)(source_lfpMember D n)=SOME n /\ source_lfpMember D n<source_lfpMembers D`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFormerEntry D env(source_lfpMember D n)n cv caps /\ cv_lparams cv=source_lfpLparams D`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_FORMER_SYNTAX_LOOKUP;SOURCE_LFP_LEVEL_PARAMS_LOOKUP];ALL_TAC] THEN
  SUBGOAL_THEN `np=LENGTH(source_lfpParams D)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_STORED_CONTAINER_PARAMETERS THEN MAP_EVERY EXISTS_TAC
     [`S:st_ops`;`env:kenv`;`ctx:source_nest_ctx`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
      `source_lfpMember D n`;`cs:(constant_val#num)list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`source_lfpMember D n`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
    `ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`ni:num`;`ty:kexpr`]SOURCE_LFP_KEY_INSTANCE_METADATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  EXISTS_TAC `D:source_lfp_datum` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_LFP_CTOR_SYNTAX_COVERAGE;SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE;
    SOURCE_LFP_CTOR_RESULT_COVERAGE;SOURCE_LFP_FIELD_BOUND_COVERAGE_LOOKUP]);;
let source_container_prior_nested_theorems=["SOURCE_CONTAINER_PRIOR_NESTED_SYNTAX",SOURCE_CONTAINER_PRIOR_NESTED_SYNTAX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED PRIOR NESTED VERIFIED] %s\n%!" name)source_container_prior_nested_theorems;;
