(* A named positivity leaf selects its actual prior stored datum and
   obtains all arities from the executed container/instance queries. *)
open Con_leche;;
open Source_former_parameters;;
open Source_nest_records;;
open Source_stored_group_selection;;
open Source_stored_lfp_signature;;

open Source_positivity_expansion_scope;;
open Source_positivity_container_positive;;
open Source_stored_lfp_state;;
open Source_stored_prior_records;;
open Source_stored_ctor_syntax_state;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_results;;
open Source_positivity_selected_datum;;
open Source_positivity_expansion_selected_datum;;
open Source_positivity_outside_keys;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_shape;;
open Source_stored_lfp_names;;
open Source_stored_ctor_syntax_state;;
open Source_stored_ctor_results;;
open Source_stored_container_parameters;;
open Source_stored_key_pointfree;;
let SOURCE_POS_EXPANSION_NAMED_METADATA = prove
 (`!S env cval blocks current r ctx u n us np cs ni ty hi leaf N m.
   source_lfpFormerRecords S env cval(APPEND blocks[current]) /\
   source_lfpStoredRecords S env cval blocks /\ source_posExpansionScope env blocks(source_ctxNames ctx) /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\ source_posPositiveContainerKey ctx u /\
   source_lfpConstructorCoverage S env blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage env cval blocks /\ source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_ctxFind ctx=Env_find env /\ source_lfpNames current=source_ctxNames ctx /\
   source_posNodeFrame r env ctx u /\ ~MEM n(source_ctxNames ctx) /\
   source_posKey u=SourceNestKey n us(source_take np(getAppArgs leaf)) /\
   source_nestContainer ctx n=SOME(np,cs) /\ LENGTH(getAppArgs leaf)=np+ni /\
   source_nestInstType ctx hi(SourceNestKey n us(source_take np(getAppArgs leaf)))=INR(ni,ty) /\
   N=source_storedDatum(APPEND blocks[current])n /\ m=source_lfpMember N n ==>
   MEM N blocks /\ source_lfpFormerRecord S N env cval /\ source_lfpTableShape N /\
   source_lfpConstructorDomains S N env /\ source_lfpCtorSyntax N env /\ source_lfpCtorResults N env /\
   source_retainedNames(source_lfpFrozenValues N)(source_lfpFrozenEnv N)cval env /\
   m<source_lfpWidth N /\ source_nthOption(source_lfpNames N)m=SOME n /\
   np=LENGTH(source_lfpParams N) /\ ni=LENGTH(source_lfpIndices N m) /\
   ?cv caps. source_lfpFormerEntry N env m n cv caps /\ cv_lparams cv=source_lfpLparams N /\
    LENGTH us=LENGTH(cv_lparams cv) /\
    (!phi. source_lfpLevel N(Level_substFn phi(cv_lparams cv)us)=Level_eval phi(source_ctxSort ctx))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM N blocks /\ source_lfpFormerRecord S N env cval /\ MEM n(source_lfpNames N)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
     `current:source_lfp_datum`;`r:source_calls`;`ctx:source_nest_ctx`;`u:source_pos_tree`]SOURCE_POS_EXPANSION_NODE_SELECTED_DATUM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_POS_OUTSIDE_KEY;SOURCE_KEYNAME];ALL_TAC] THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_KEYNAME] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpTableShape N /\ source_lfpConstructorDomains S N env /\ source_lfpCtorSyntax N env /\
    source_lfpCtorResults N env /\ source_retainedNames(source_lfpFrozenValues N)(source_lfpFrozenEnv N)cval env`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_SHAPE_COVERAGE;SOURCE_LFP_CONSTRUCTOR_COVERAGE;SOURCE_LFP_CTOR_SYNTAX_COVERAGE;
     SOURCE_LFP_CTOR_RESULT_COVERAGE;SOURCE_LFP_NAME_COVERAGE];ALL_TAC] THEN
  SUBGOAL_THEN `m<source_lfpMembers N /\ source_nthOption(source_lfpNames N)m=SOME n` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL[`N:source_lfp_datum`;`n:kname`]SOURCE_LFP_MEMBER_SELECTED) THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?cv caps. source_lfpFormerEntry N env m n cv caps`
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX];ALL_TAC] THEN
  SUBGOAL_THEN `np=LENGTH(source_lfpParams N)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_STORED_CONTAINER_PARAMETERS THEN MAP_EVERY EXISTS_TAC
     [`S:st_ops`;`env:kenv`;`ctx:source_nest_ctx`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
      `m:num`;`cs:(constant_val#num)list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(ISPECL[`N:source_lfp_datum`;`env:kenv`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
   `ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`source_take np(getAppArgs leaf)`;`ni:num`;`ty:kexpr`]
   SOURCE_LFP_KEY_INSTANCE_METADATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SOURCE_TAKE_LENGTH_EQ;LE_ADD];STRIP_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];
    MAP_EVERY EXISTS_TAC[`cv:constant_val`;`caps:ind_caps`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_LFP_LEVEL_PARAMS_LOOKUP THEN MAP_EVERY EXISTS_TAC
     [`env:kenv`;`m:num`;`n:kname`;`caps:ind_caps`] THEN
    ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_ENTRY]]);;
let source_positivity_expansion_named_metadata_theorems=[
 "SOURCE_POS_EXPANSION_NAMED_METADATA",SOURCE_POS_EXPANSION_NAMED_METADATA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY EXPANSION NAMED METADATA VERIFIED] %s\n%!" name)source_positivity_expansion_named_metadata_theorems;;
