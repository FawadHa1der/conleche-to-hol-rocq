(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_container_history_accepted_ctor_results;;
open Source_anyfuel_container_history_accepted_ctor_return_guards;;
open Source_anyfuel_container_history_accepted_ctor_syntax_coverage;;
open Source_anyfuel_container_history_accepted_stored_field_bounds;;
open Source_anyfuel_prefix;;
open Source_basis_native;;
open Source_block_formers;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_ctor_results;;
open Source_container_history_accepted_ctor_return_guards;;
open Source_container_history_accepted_ctor_syntax_coverage;;
open Source_container_history_accepted_recursive_coverages;;
open Source_container_history_accepted_stored_field_bounds;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_container_lfp_state;;
open Source_ctor_accepted_calls;;
open Source_nat_growth;;
open Source_recorded_lfp_shape;;
open Source_resolution_lookup_growth;;
open Source_stored_ctor_results;;
open Source_stored_ctor_return_guards;;
open Source_stored_field_bounds_state;;
open Source_stored_lfp_names;;
open Source_stored_lfp_shape;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_COVERAGES = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st iws blocks.
   SetTheory S /\ source_blockLevelParams p /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_lfpContainerSupportedState S(source_flattenEnv base)cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorReturnGuardCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorResultCoverage(source_flattenEnv base)blocks /\ source_lfpFieldBoundCoverage S blocks /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css outs=INR T ==>

   source_lfpShapeCoverage(APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs]) /\
   source_lfpCtorSyntaxCoverage(source_consBlockCtors(source_bs_nP p1)css out)(APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs]) /\
   source_lfpCtorReturnGuardCoverage(source_consBlockCtors(source_bs_nP p1)css out)(APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs]) /\
   source_lfpCtorResultCoverage(source_consBlockCtors(source_bs_nP p1)css out)(APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs]) /\
   source_lfpFieldBoundCoverage S(APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs])`,

  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_blockLevelParams p1` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_SORT_LEVEL_PARAMS];ALL_TAC] THEN
  SUBGOAL_THEN `source_lookupGrowth(source_flattenEnv base)(source_consBlockCtors(source_bs_nP p1)css out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_TRANS THEN EXISTS_TAC `out:kenv` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_ACCEPTED_FORMERS_LOOKUP_GROWTH THEN
      MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;`p1:source_block_shape`] THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`out:kenv`;`out:kenv`;`p1:source_block_shape`;`source_zip(source_bs_members p1)(cvs:constant_val list)`;
       `(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`;`source_bs_nP p1`]SOURCE_ACCEPTED_CTORS_LOOKUP_GROWTH) THEN ASM_REWRITE_TAC[FST]];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_SHAPE_APPEND THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_ACCEPTED_LFP_TABLE_SHAPE THEN
    MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
      `hs:kexpr list`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_SYNTAX_COVERAGE) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE_APPEND THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE_EXTEND THEN EXISTS_TAC `source_flattenEnv base` THEN ASM_REWRITE_TAC[GSYM SOURCE_LOOKUP_GROWTH];
      MATCH_MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_RETURN_GUARDS) THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC SOURCE_LFP_CTOR_RESULT_COVERAGE_APPEND THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_LFP_CTOR_RESULT_COVERAGE_EXTEND THEN EXISTS_TAC `source_flattenEnv base` THEN ASM_REWRITE_TAC[GSYM SOURCE_LOOKUP_GROWTH];
      MATCH_MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_RESULTS) THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC SOURCE_LFP_FIELD_BOUND_COVERAGE_APPEND THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_STORED_FIELD_BOUNDS) THEN ASM_REWRITE_TAC[]]);;
let source_anyfuel_container_history_accepted_recursive_coverages_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_COVERAGES",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_COVERAGES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_accepted_recursive_coverages_theorems;;
