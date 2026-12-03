(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_container_history_accepted_recursive_former_state;;
open Source_anyfuel_container_history_recursive_formers;;
open Source_anyfuel_container_history_services;;
open Source_anyfuel_prefix;;
open Source_container_history_installed_state;;
open Source_container_history_state;;
open Source_container_lfp_state;;
open Source_container_static_state;;
open Source_stored_lfp_state;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_RECORDED_RECOVERY_MODEL = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st iws blocks D.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv base)cval blocks /\
   source_blockLevelParams p /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css outs=INR T /\
   D=source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs ==>
   GradedEnvModel S(source_flattenEnv base)cval /\
   (!phi. source_callsSound S cval(source_flattenEnv base)phi(source_pureKnot mode anyFuel)) /\
   (!phi. source_callsSound S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out phi(source_pureKnot mode anyFuel)) /\
   source_lfpFormerRecord S D out(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_containerHistoryInstalledState S(source_flattenEnv base)cval blocks` THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;SOURCE_LFP_CONTAINER_STATIC_STATE] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE];ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE;SOURCE_ANYFUEL_CONTAINER_AVAILABLE_HISTORY_STATE_CORE];ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_FORMERS_STATE_CORE) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_FORMER_STATE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[SOURCE_LFP_CONTAINER_FORMER_STATE;SOURCE_LFP_FORMER_RECORDS] THEN
  DISCH_THEN(CONJUNCTS_THEN2(MP_TAC o SPEC `D:source_lfp_datum`)(K ALL_TAC)) THEN
  ASM_REWRITE_TAC[MEM_APPEND;MEM]);;
let source_anyfuel_container_history_actual_recovery_model_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_RECORDED_RECOVERY_MODEL",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_RECORDED_RECOVERY_MODEL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_history_actual_recovery_model_theorems;;
