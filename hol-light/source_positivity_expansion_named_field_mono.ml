(* The actual named PosDeriv field rules, including root cache reuse,
   inherit their monotonicity from the recursively checked frame. *)
open Con_leche;;
open Source_checked_prefix_frames;;
open Source_claims;;
open Source_nest_records;;
open Source_positivity_container_positive;;
open Source_semantic_services;;
open Source_syntax;;

open Source_positivity_expansion_named_mono;;
open Source_positivity_stage_scope;;
open Source_stored_prior_records;;
open Source_positivity_monotone_variables;;
open Source_positivity_monotone_steps;;
open Source_positivity_monotone_context;;
open Source_nested_variable_types;;
open Source_nat_reduction;;
open Source_former_parameters;;
open Source_block_constructors;;
open Source_field_frames;;
let SOURCE_POS_EXPANSION_NAMED_FIELD_CASE = prove
 (`!S env cval blocks phi r ctx prog anc d e w n us np local ni cty grp ts rel.
   SetTheory S /\ EnvModel_pred S env cval /\ source_callsSound S cval env phi r /\ source_ctxFind ctx=Env_find env /\
   source_lfpStoredRecords S env cval blocks /\ source_posExpansionScope env blocks(source_ctxNames ctx) /\
   ~MEM n(source_ctxNames ctx) /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\
   source_frame d e /\ source_nestedVariableTypes S cval env phi rel d e /\ source_posMonoContext S ctx prog d rel /\
   source_call_whnf r env d e=INR w /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w /\ getAppFn w=EConst n us /\
   source_nestContainer ctx n=SOME(np,local) /\ LENGTH(getAppArgs w)=np+ni /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a)(source_drop np(getAppArgs w)) /\
   ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_hiAt ctx(LENGTH anc))(source_take np(getAppArgs w)) /\
   source_nestInstType ctx(source_hiAt ctx(LENGTH prog))(SourceNestKey n us(source_take np(getAppArgs w)))=INR(ni,cty) /\
   source_posDeriv r env ctx(SourcePosFrame anc us(source_take np(getAppArgs w))grp)ts /\
   MEM n(MAP FST grp) /\ (anc=prog \/ anc=[]) /\
   source_posFrameMono S cval env phi ctx anc us(source_take np(getAppArgs w))grp ==>
   source_monoOn S cval env phi rel(source_readAt d e)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC(CONJUNCTS th)) THEN
  SUBGOAL_THEN `0<np` ASSUME_TAC THENL
   [MP_TAC(SPECL[`w:kexpr`;`n:kname`;`us:klevel list`;`source_ctxNames ctx`;`source_ctxNumParams ctx`;
     `source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;`np:num`]SOURCE_OCCURRING_CONTAINER_POSITIVE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `source_redClaim S cval env phi d e w` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SOUND];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d w /\ source_nestedVariableTypes S cval env phi rel d w` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RED_CLAIM;SOURCE_POS_VARIABLE_REDUCTION];ALL_TAC] THEN
  SUBGOAL_THEN `mkAppN(EConst n us)(APPEND(source_take np(getAppArgs w))(source_drop np(getAppArgs w)))=w` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_TAKE_DROP] THEN ASM_MESON_TAC[MKAPPN_GETAPP];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_frame(source_hiAt ctx(LENGTH(anc:source_nest_hole list))))(source_take np(getAppArgs w))` ASSUME_TAC THENL
   [SUBGOAL_THEN `ALL(source_frame d)(source_take np(getAppArgs w))` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;ALL_APPEND];ALL_TAC] THEN
    REWRITE_TAC[GSYM ALL_MEM;SOURCE_FRAME] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN
    ASM_MESON_TAC[ALL_MEM;SOURCE_FRAME;SOURCE_WSCOPED_RANGE_TIGHTEN];ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(anc:source_nest_hole list))<=d` MP_TAC THENL
   [DISJ_CASES_TAC(ASSUME `anc:source_nest_hole list=prog \/ anc=[]`) THENL
     [ASM_MESON_TAC[SOURCE_POS_MONO_CONTEXT];
      SUBGOAL_THEN `source_hiAt ctx 0<=source_hiAt ctx(LENGTH(prog:source_nest_hole list))` ASSUME_TAC THENL
       [REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES] THEN MESON_TAC[LE_ADD;ADD_ASSOC];ASM_MESON_TAC[SOURCE_POS_MONO_CONTEXT;LENGTH;LE_TRANS]]];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o REWRITE_RULE[LE_EXISTS]) THEN
  MATCH_MP_TAC SOURCE_POS_MONOTONE_REDUCTION THEN EXISTS_TAC `w:kexpr` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC SOURCE_NESTED_VARIABLE_TYPED THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)[GSYM(ASSUME `mkAppN(EConst n us)(APPEND(source_take np(getAppArgs w))(source_drop np(getAppArgs w)))=w`)] THEN
  MATCH_MP_TAC SOURCE_POS_EXPANSION_NAMED_MONO THEN
  MAP_EVERY EXISTS_TAC[`blocks:source_lfp_datum list`;`r:source_calls`;`prog:source_nest_hole list`;
   `np:num`;`local:(constant_val#num)list`;`ni:num`;`cty:kexpr`;`grp:(kname#kexpr)list`;`ts:source_pos_tree list`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC SOURCE_TAKE_LENGTH_EQ THEN ASM_REWRITE_TAC[LE_ADD];
    ASM_REWRITE_TAC[SOURCE_DROP_LENGTH;ADD_SUB;ADD_SUB2];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;
let source_positivity_expansion_named_field_mono_theorems=["SOURCE_POS_EXPANSION_NAMED_FIELD_CASE",SOURCE_POS_EXPANSION_NAMED_FIELD_CASE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY EXPANSION NAMED FIELD MONO VERIFIED] %s\n%!" name)source_positivity_expansion_named_field_mono_theorems;;
