(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_candidate;;
open Source_anyfuel_container_history_recursive_ctor_accepted;;
open Source_anyfuel_prefix;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_operator_bounds;;
open Source_container_history_ctor_assignment_member;;
open Source_container_history_recursive_ctor_accepted;;
open Source_container_history_recursive_ctor_assignment;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_container_lfp_state;;
open Source_ctor_entry_outputs;;
open Source_ctor_entry_values;;
open Source_root_ctor_origins;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CTOR_ASSIGNMENT_MEMBER = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel allouts rootst iws first cv nf blocks.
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
   MEM(cv,nf)(source_allCtors p1) ==>
   !phi rho. st_mem S(source_recordedCtorValue S cval(source_flattenEnv base)
      (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts cv phi)
     (interp S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out(cv_type cv)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`p1:source_block_shape`;`allouts:((source_nest_kind list#kexpr)list)list`;`cv:constant_val`;`nf:num`]
    SOURCE_RECORDED_CTOR_SELECTED) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `n:num`(X_CHOOSE_THEN `closed:kexpr` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1) /\ source_ctxNames ctx=source_memberNames p1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT;SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  SUBGOAL_THEN `ALL2(ALL2(source_recordedCtorCall(source_pureKnot mode anyFuel)out ctx hs))(MAP source_ms_ctors(source_bs_members p1))allouts`
   ASSUME_TAC THENL
   [MP_TAC(SPECL[`css:((constant_val#num)list)list`;`source_pureKnot mode anyFuel`;`out:kenv`;`ctx:source_nest_ctx`;`hs:kexpr list`;
     `source_emptyNestState`;`allouts:((source_nest_kind list#kexpr)list)list`;`rootst:source_nest_state`]SOURCE_ROOT_CTOR_CALLS) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`p1:source_block_shape`;`allouts:((source_nest_kind list#kexpr)list)list`;
    `source_recordedCtorCall(source_pureKnot mode anyFuel)out ctx hs`;`cv:constant_val`;`m:num`;`j:num`;`n:num`;`closed:kexpr`]
    SOURCE_CTOR_ENTRY_OUTPUT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ks:source_nest_kind list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `!phi. source_recordedCtorValue S cval(source_flattenEnv base)
    (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts cv phi=
    source_namedRecordedCtor S cval(source_flattenEnv base)
    (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts cv n j closed phi`
   (fun th->REWRITE_TAC[th]) THENL [GEN_TAC THEN MATCH_MP_TAC SOURCE_RECORDED_CTOR_VALUE_RUN THEN EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`allouts:((source_nest_kind list#kexpr)list)list`;
    `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;`cv:constant_val`;`n:num`;`j:num`;
    `ks:source_nest_kind list`;`closed:kexpr`;`m:num`;`blocks:source_lfp_datum list`]SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_ACCEPTED_CONSTRUCTOR) THEN ASM_REWRITE_TAC[]);;
let source_anyfuel_container_history_recursive_ctor_assignment_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CTOR_ASSIGNMENT_MEMBER",SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CTOR_ASSIGNMENT_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_recursive_ctor_assignment_theorems;;
