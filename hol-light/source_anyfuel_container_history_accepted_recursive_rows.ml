(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_container_history_accepted_recursive_row_access;;
open Source_anyfuel_prefix;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_recursive_row_access;;
open Source_container_history_accepted_recursive_rows;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_container_lfp_state;;
open Source_recursive_rows_collect;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_ROWS = prove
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
   source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css outs=INR T ==>
   ?af. source_recursiveRows S cval(source_flattenEnv base)phi(source_consValues values rho)
    (Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))(source_contextIndices ctx)(iws phi)
    (source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values(iws phi))
    (source_recordedFields ctx p1 outs)(source_recordedResults ctx p1 outs)(\m j i. source_kindOrdinary(source_getDefault(FST(source_getDefault(source_getDefault outs m[])j([],EBVar 0)))i SourceOrdinary))af`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RECURSIVE_ROWS_COLLECT THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`j:num`;`fs:kexpr list`] THEN BETA_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_ROW_ACCESS) THEN ASM_REWRITE_TAC[]);;
let source_anyfuel_container_history_accepted_recursive_rows_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_ROWS",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_ROWS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_accepted_recursive_rows_theorems;;
