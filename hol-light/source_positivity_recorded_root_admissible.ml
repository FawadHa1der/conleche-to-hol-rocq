(* Accepted former checks construct the root candidate context. The
   existing declaration transfer carries it to the installed model. *)
open Con_leche;;
open Source_recorded_candidate_satisfaction;;
open Source_positivity_root_candidate_admissible;;
open Source_former_context_transfer;;
open Source_recorded_lfp_data;;
let SOURCE_POS_RECORDED_ROOT_ADMISSIBLE = prove
 (`!S cval env phi r p isRec out cvs p1 first ctx hs iws outs current params X
    next out2 blocks rows dt target child G.
   SetTheory S /\ GradedEnvModel S env cval /\ (!psi. source_callsSound S cval env psi r) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_nthOption cvs 0=SOME first /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   current=source_recordedLfpData S cval env ctx iws p1 outs /\ source_lfpParamSat S current phi params /\
   source_lfpTableShape current /\
   GradedTransfer S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out next out2 /\
   source_posAncestor rows child=[] /\
   source_posReadback S next out2 phi ctx[]dt target=
    source_lfpFrame S current phi params(source_lfpCarrier S current phi params) /\
   c_inTupleSpace(st_core S)(source_lfpLevel current phi)(source_lfpWidth current)
    (source_lfpIndexSpace S current phi params)X ==>
   source_posAdmissibleValues S next out2 phi ctx(APPEND(source_ctxParams ctx)hs)blocks current rows params dt target child
    (c_nestAddOwn(st_core S)G 0(source_lfpWidth current)(source_lfpIndexSpace S current phi params)X)
    (source_lfpFrame S current phi params X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GSat S next out2(source_variableContext(APPEND(source_ctxParams ctx)hs))phi
   (source_lfpFrame S current phi params X)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GSAT_GRADED_TRANSFER THEN MAP_EVERY EXISTS_TAC
     [`source_recordedFormerReadings S cval env ctx iws p1 outs cvs`;`out:kenv`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_RECORDED_CANDIDATE_SATISFACTION THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`first:constant_val`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_POS_ROOT_CANDIDATE_ADMISSIBLE THEN
  ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_RAW] THEN ASM_MESON_TAC[]);;
let source_positivity_recorded_root_admissible_theorems=[
 "SOURCE_POS_RECORDED_ROOT_ADMISSIBLE",SOURCE_POS_RECORDED_ROOT_ADMISSIBLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY RECORDED ROOT ADMISSIBLE VERIFIED] %s\n%!" name)source_positivity_recorded_root_admissible_theorems;;
