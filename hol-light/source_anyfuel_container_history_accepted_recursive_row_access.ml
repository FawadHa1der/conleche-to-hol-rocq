(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_positivity;;
open Source_accepted_root_records;;
open Source_anyfuel_accepted_positivity;;
open Source_anyfuel_container_history_accepted_fields_bound_on;;
open Source_anyfuel_container_history_accepted_recursive_support;;
open Source_anyfuel_container_history_accepted_root_finite_rows;;
open Source_anyfuel_prefix;;
open Source_anyfuel_recursive_result_table;;
open Source_constructor_family;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_fields_bound_on;;
open Source_container_history_accepted_operator_bounds;;
open Source_container_history_accepted_recursive_row_access;;
open Source_container_history_accepted_recursive_support;;
open Source_container_history_accepted_root_finite_rows;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_container_lfp_state;;
open Source_ctor_row_support;;
open Source_finite_row_access;;
open Source_nest_records;;
open Source_nonrecursive_former_install;;
open Source_recorded_operator_bounds;;
open Source_recorded_row_exact;;
open Source_recursive_reading_table;;
open Source_recursive_result_table;;
open Source_resolution_fields;;
open Source_root_candidate_occurrences;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_ROW_ACCESS = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st iws blocks first phi rho values m j fs.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_lfpContainerSupportedState S(source_flattenEnv base)cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorReturnGuardCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorResultCoverage(source_flattenEnv base)blocks /\ source_lfpFieldBoundCoverage S blocks /\
   source_nthOption cvs 0=SOME first /\
   source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css outs=INR T /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p1 outs m)j=SOME fs ==>
   ?af. (!n s s'. source_telescopeAgree(LENGTH(source_ctxNames ctx))(\i. source_kindOrdinary(source_getDefault(FST(source_getDefault(source_getDefault outs m[])j([],EBVar 0)))i SourceOrdinary))n s s' ==> af n s=af n s') /\
    source_ordinaryReadings S cval(source_flattenEnv base)phi(LENGTH(source_ctxNames ctx))(\i. source_kindOrdinary(source_getDefault(FST(source_getDefault(source_getDefault outs m[])j([],EBVar 0)))i SourceOrdinary))0 fs /\
    source_teleAcc S cval(source_flattenEnv base)phi(Level_eval phi(source_ctxSort ctx))af 0
     (source_memberOccurrence(LENGTH(source_ctxNames ctx))(source_contextIndices ctx))(source_candidateRel S cval(source_flattenEnv base)phi(source_consValues values rho)
     (Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))(source_contextIndices ctx)(iws phi)
     (source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values(iws phi)))fs /\
    ALL(source_noHoles(source_afterHoles(\i. i<LENGTH(source_ctxNames ctx))fs))
      (source_getDefault(source_recordedResults ctx p1 outs m)j[])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL2(ALL2(source_finiteFieldRow S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out phi(source_pureKnot mode anyFuel)ctx source_whnfWalkFuel [](source_hiAt ctx 0)(source_candidateRel S cval(source_flattenEnv base)phi(source_consValues values rho)
     (Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))(source_contextIndices ctx)(iws phi)
     (source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values(iws phi)))))css outs` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_ROOT_FINITE_ROWS) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL2(ALL2(\c:constant_val#num. \q:source_nest_kind list#kexpr.
    source_constsResolve(source_flattenEnv base)(SND q)))css outs` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_RECORD_SUPPORT) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1) /\ source_ctxNames ctx=source_memberNames p1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT;Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY];ALL_TAC] THEN
  SUBGOAL_THEN `?c:constant_val#num. ?q:source_nest_kind list#kexpr. source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME c /\
    source_nthOption(source_getDefault outs m[])j=SOME q /\ fs=source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q)`
   (X_CHOOSE_THEN `c:constant_val#num`(X_CHOOSE_THEN `q:source_nest_kind list#kexpr` STRIP_ASSUME_TAC)) THENL
   [MATCH_MP_TAC SOURCE_CTOR_FIELDS_INVERSE THEN
    UNDISCH_TAC `source_nthOption(source_recordedFields ctx p1 outs m)j=SOME fs` THEN
    REWRITE_TAC[SOURCE_RECORDED_FIELDS;SOURCE_BOUNDED_CTOR_FIELDS;EQT_INTRO(ASSUME `m<LENGTH(source_ctxNames ctx)`);SOURCE_HI_AT;ADD_CLAUSES];ALL_TAC] THEN
  SUBGOAL_THEN `!P:constant_val#num->source_nest_kind list#kexpr->bool.
    ALL2(ALL2 P)css outs ==> P c q` ASSUME_TAC THENL
   [X_GEN_TAC `P:constant_val#num->source_nest_kind list#kexpr->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_ALL2_NTH THEN MAP_EVERY EXISTS_TAC[`source_ms_ctors(source_blockMemberAt p1 m)`;
     `source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[]`;`j:num`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CTOR_RELATION_AT THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_finiteFieldRow S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out phi(source_pureKnot mode anyFuel)ctx source_whnfWalkFuel [](source_hiAt ctx 0)(source_candidateRel S cval(source_flattenEnv base)phi(source_consValues values rho)
     (Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))(source_contextIndices ctx)(iws phi)
     (source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values(iws phi))) c q /\ source_constsResolve(source_flattenEnv base)(SND q)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_whnfFrames(source_pureKnot mode anyFuel)out /\
    source_retainedNames cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_ANYFUEL_ACCEPTED_FORMERS_WHNF_FRAMES];
      REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_RETAINED]];ALL_TAC] THEN
  SUBGOAL_THEN `source_fieldsBoundOn S cval(source_flattenEnv base)phi(Level_eval phi(source_ctxSort ctx))(source_candidateRel S cval(source_flattenEnv base)phi(source_consValues values rho)
     (Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))(source_contextIndices ctx)(iws phi)
     (source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values(iws phi)))fs` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_FIELDS_BOUND_ON) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_closedOccurrence ctx [](source_hiAt ctx 0)=
    source_memberOccurrence(LENGTH(source_ctxNames ctx))(source_contextIndices ctx)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_CANDIDATE_OCCURRENCE THEN MAP_EVERY EXISTS_TAC
     [`source_pureKnot mode anyFuel`;`source_flattenEnv base`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`hs:kexpr list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_getDefault(source_getDefault outs m[])j([],EBVar 0)=q:source_nest_kind list#kexpr` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GET_DEFAULT_NTH THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;`source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs`;
   `out:kenv`;`phi:kname->num`;`source_pureKnot mode anyFuel`;`ctx:source_nest_ctx`;`source_whnfWalkFuel`;
   `c:constant_val#num`;`q:source_nest_kind list#kexpr`;`source_candidateRel S cval(source_flattenEnv base)phi(source_consValues values rho)
     (Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))(source_contextIndices ctx)(iws phi)
     (source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values(iws phi))`]SOURCE_FINITE_ROW_ACCESS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];DISCH_THEN(X_CHOOSE_THEN `af:num->(num->V)->V` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `ALL(source_noHoles(source_afterHoles(\i. i<LENGTH(source_ctxNames ctx))fs))
    (source_getDefault(source_recordedResults ctx p1 outs m)j[])` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ds:kdeclaration list`;`source_pureKnot mode anyFuel`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `source_pureKnot mode anyFuel`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;
    `outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`;`m:num`;`j:num`;`fs:kexpr list`]
    SOURCE_ANYFUEL_ACCEPTED_RECURSIVE_RESULT_AT) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];REWRITE_TAC[]];ALL_TAC] THEN
  EXISTS_TAC `af:num->(num->V)->V` THEN ASM_MESON_TAC[]);;
let source_anyfuel_container_history_accepted_recursive_row_access_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_ROW_ACCESS",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_ROW_ACCESS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_accepted_recursive_row_access_theorems;;
