(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_candidate;;
open Source_accepted_lfp;;
open Source_anyfuel_container_history_accepted_root_support_guards;;
open Source_anyfuel_container_history_recursive_formers;;
open Source_anyfuel_container_history_services;;
open Source_anyfuel_prefix;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_root_finite_rows;;
open Source_container_history_accepted_root_support_guards;;
open Source_container_history_recursive_formers;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_container_lfp_state;;
open Source_container_prior_root_rows;;
open Source_positive_container_coverage;;
open Source_recorded_prior_support;;
open Source_root_candidate_frame;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_names;;
open Source_stored_lfp_state;;
open Source_stored_prior_records;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_ROOT_FINITE_ROWS = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st iws blocks first phi rho values.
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
   source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values ==>
   source_keysAll(source_nestedKeyUsable S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out phi ctx)st /\
   ALL2(ALL2(source_finiteFieldRow S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out phi(source_pureKnot mode anyFuel)ctx source_whnfWalkFuel [](source_hiAt ctx 0)
    (source_candidateRel S cval(source_flattenEnv base)phi(source_consValues values rho)
     (Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))(source_contextIndices ctx)(iws phi)
     (source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values(iws phi)))))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!psi. source_callsSound S cval(source_flattenEnv base)psi(source_pureKnot mode anyFuel)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE;SOURCE_ANYFUEL_CONTAINER_AVAILABLE_HISTORY_STATE_CORE];ALL_TAC] THEN
  SUBGOAL_THEN `GradedEnvModel S(source_flattenEnv base)cval` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpStoredRecords S(source_flattenEnv base)cval blocks /\
    source_lfpContainerCover(source_flattenEnv base)blocks` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CONTAINER_SUPPORTED_RECORDS THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpPriorContainerCover(source_flattenEnv base)out blocks` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_FORMERS_CONTAINER_COVER THEN MAP_EVERY EXISTS_TAC
     [`source_pureKnot mode anyFuel`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;`p1:source_block_shape`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;`source_pureKnot mode anyFuel`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;
    `ctx:source_nest_ctx`;`hs:kexpr list`;`iws:(kname->num)->num->num`;
    `outs:((source_nest_kind list#kexpr)list)list`;`blocks:source_lfp_datum list`]SOURCE_RECORDED_PRIOR_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_containerAvailableHistoryState S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_FORMERS_STATE THEN MAP_EVERY EXISTS_TAC
     [`ds:kdeclaration list`;`source_pureKnot mode anyFuel`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;
      `hs:kexpr list`;`source_pureKnot mode anyFuel`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;
      `mode:source_mode`;`anyFuel:num`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_callsSound S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out phi(source_pureKnot mode anyFuel) /\
    GradedEnvModel S out(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs) /\ source_envScoped out` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE;SOURCE_ANYFUEL_CONTAINER_AVAILABLE_HISTORY_STATE_CORE;SOURCE_CONTAINER_HISTORY_STATE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;
    `base:source_full_env`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;
    `ctx:source_nest_ctx`;`hs:kexpr list`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;
    `mode:source_mode`;`anyFuel:num`]SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_ROOT_SUPPORT_GUARDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxFind ctx=Env_find out` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestedRelationFrame S ctx(Level_eval phi(source_ctxSort ctx))[](source_hiAt ctx 0)(source_candidateRel S cval(source_flattenEnv base)phi(source_consValues values rho)
     (Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))(source_contextIndices ctx)(iws phi)
     (source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values(iws phi)))`
   ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_ACCEPTED_INDEX_SPACE] THEN MATCH_MP_TAC SOURCE_ROOT_CANDIDATE_RELATION THEN MAP_EVERY EXISTS_TAC
     [`source_pureKnot mode anyFuel`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
      `p1:source_block_shape`;`hs:kexpr list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `!r1 r2. (source_candidateRel S cval(source_flattenEnv base)phi(source_consValues values rho)
     (Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))(source_contextIndices ctx)(iws phi)
     (source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values(iws phi)))r1 r2 ==>
    GSat S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out(source_variableContext(APPEND(source_ctxParams ctx)hs))phi r1 /\
    GSat S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out(source_variableContext(APPEND(source_ctxParams ctx)hs))phi r2` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INSTALLED_ROOT_RELATED_CONTEXT THEN MAP_EVERY EXISTS_TAC
     [`source_pureKnot mode anyFuel`;`p:source_block_shape`;`isRec:bool`;`first:constant_val`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CONTAINER_PRIOR_ROOT_FINITE_ROWS THEN MAP_EVERY EXISTS_TAC
   [`blocks:source_lfp_datum list`;`source_flattenEnv base`;`hs:kexpr list`] THEN ASM_REWRITE_TAC[]);;
let source_anyfuel_container_history_accepted_root_finite_rows_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_ROOT_FINITE_ROWS",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_ROOT_FINITE_ROWS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_accepted_root_finite_rows_theorems;;
