(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_container_history_recursive_ctor_assignment;;
open Source_anyfuel_container_history_recursive_formers;;
open Source_anyfuel_prefix;;
open Source_block_shape;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_operator_bounds;;
open Source_container_history_ctor_assignment_ready;;
open Source_container_history_recursive_ctor_assignment;;
open Source_container_history_recursive_ctor_ready;;
open Source_container_history_recursive_formers;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_container_lfp_state;;
open Source_ctor_checked_signatures;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CTOR_ASSIGNMENT_READY = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel allouts rootst iws first blocks.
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
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first ==>
   source_formersReady S out(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)
    (\i cv. source_recordedCtorValue S cval(source_flattenEnv base)
      (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts cv)0
    (MAP FST(source_allCtors p1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CTORS_READY_CHECKED THEN EXISTS_TAC `source_pureKnot mode anyFuel` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_FORMERS_STATE_CORE THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;`hs:kexpr list`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`rootst:source_nest_state`] THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
    MP_TAC(SPECL[`source_zip(source_bs_members p1)(cvs:constant_val list)`;`source_pureKnot mode anyFuel`;`out:kenv`;`out:kenv`;`p1:source_block_shape`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`]SOURCE_CHECKED_CTOR_SIGNATURES) THEN ASM_REWRITE_TAC[SOURCE_BLOCK_ALL_CTORS];
    MAP_EVERY X_GEN_TAC[`cv:constant_val`;`phi:kname->num`;`rho:num->V`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `?nf. MEM(cv,nf)(source_allCtors p1)`(X_CHOOSE_TAC `nf:num`) THENL
     [UNDISCH_TAC `MEM(cv:constant_val)(MAP FST(source_allCtors p1))` THEN
      REWRITE_TAC[MEM_MAP;EXISTS_PAIR_THM;FST] THEN MESON_TAC[];ALL_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`allouts:((source_nest_kind list#kexpr)list)list`;
      `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;`cv:constant_val`;`nf:num`;`blocks:source_lfp_datum list`]
      SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CTOR_ASSIGNMENT_MEMBER) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;
let source_anyfuel_container_history_recursive_ctor_ready_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CTOR_ASSIGNMENT_READY",SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CTOR_ASSIGNMENT_READY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_recursive_ctor_ready_theorems;;
