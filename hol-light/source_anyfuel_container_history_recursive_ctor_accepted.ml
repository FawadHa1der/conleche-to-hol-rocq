(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_candidate;;
open Source_anyfuel_container_history_recursive_ctor_member;;
open Source_anyfuel_prefix;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_operator_bounds;;
open Source_container_history_nonrecursive_ctor_accepted;;
open Source_container_history_recursive_ctor_accepted;;
open Source_container_history_recursive_ctor_member;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_container_lfp_state;;
open Source_ctor_accepted_calls;;
open Source_root_ctor_origins;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_ACCEPTED_CONSTRUCTOR = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel allouts rootst iws first cv nf j ks closed m blocks.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\ source_nestUniform ctx css=INR T /\
   source_lfpContainerSupportedState S(source_flattenEnv base)cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorReturnGuardCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorResultCoverage(source_flattenEnv base)blocks /\ source_lfpFieldBoundCoverage S blocks /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME(cv,nf) /\
   source_nthOption(source_getDefault allouts m[])j=SOME(ks,closed) ==>
   !phi rho. st_mem S(source_namedRecordedCtor S cval(source_flattenEnv base)
      (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts cv nf j closed phi)
     (interp S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out(cv_type cv)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`source_flattenEnv base`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]
    SOURCE_ACCEPTED_CTOR_CALL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cvTa:constant_val`(X_CHOOSE_THEN `checked:constant_val#klevel list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_recordedCtorCall(source_pureKnot mode anyFuel)out ctx hs(cv,nf)(ks,closed)` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_ROOT_INDEXED_CTOR_CALL THEN
    MAP_EVERY EXISTS_TAC[`css:((constant_val#num)list)list`;`allouts:((source_nest_kind list#kexpr)list)list`;
      `source_emptyNestState`;`rootst:source_nest_state`;`p1:source_block_shape`;`m:num`;`j:num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT];ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT]];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RECORDED_CTOR_CALL] THEN
  DISCH_THEN(X_CHOOSE_THEN `cs:(constant_val#num)list`(X_CHOOSE_THEN `st:source_nest_state`
    (X_CHOOSE_THEN `os:(source_nest_kind list#kexpr)list`(X_CHOOSE_THEN `st':source_nest_state` ASSUME_TAC)))) THEN
  MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_NAMED_CONSTRUCTOR THEN
  MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`rootst:source_nest_state`;
    `first:constant_val`;`cvTa:constant_val`;`ks:source_nest_kind list`;`cv_name(source_ms_cvT(source_blockMemberAt p1 m))`;`m:num`;
    `cs:(constant_val#num)list`;`st:source_nest_state`;`os:(source_nest_kind list#kexpr)list`;`st':source_nest_state`;
    `checked:constant_val#klevel list`;`source_bs_resSort p1`;`source_bs_isProp p1`;`source_bs_large p1`;`blocks:source_lfp_datum list`] THEN ASM_REWRITE_TAC[]);;
let source_anyfuel_container_history_recursive_ctor_accepted_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_ACCEPTED_CONSTRUCTOR",SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_ACCEPTED_CONSTRUCTOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_recursive_ctor_accepted_theorems;;
