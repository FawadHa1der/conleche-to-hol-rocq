(* Arbitrary-fuel variant; syntactic prefix shape is derived by the actual
   mixed-fuel run induction. The original fixed-fuel source is unchanged. *)
(* Full prior history supplies the temporary available checker services. *)
open Con_leche;;
open Source_container_history_recursive_formers;;
open Source_fueled_core;;
open Source_fueled_scopes;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_fueled_former_history;;
let SOURCE_FUELED_HISTORY_ACTUAL_FORMERS_STATE = prove
 (`!S cval r base p isRec out cvs p1 ctx hs cr css sorts mode fuel outs st iws.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\
   (!phi. source_callsSound S cval(source_flattenEnv base)phi r) /\
   source_fueledPrefixShape base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode fuel)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   source_containerAvailableHistoryState S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC(SPEC_ALL SOURCE_FUELED_ACTUAL_FORMERS_HISTORY) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE_AVAILABLE]);;
let SOURCE_FUELED_HISTORY_ACTUAL_FORMERS_CALLS = prove
 (`!S cval base p isRec out cvs p1 ctx hs css sorts mode fuel outs st iws.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_fueledPrefixShape base /\
   source_checkBlockInds(source_pureKnot mode fuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_pureKnot mode fuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode fuel)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   !phi. source_callsSound S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out phi(source_pureKnot mode fuel)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC(SPEC_ALL SOURCE_FUELED_ACTUAL_FORMERS_HISTORY_CALLS) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE_AVAILABLE]);;
let source_fueled_history_formers_theorems=["SOURCE_FUELED_HISTORY_ACTUAL_FORMERS_STATE",SOURCE_FUELED_HISTORY_ACTUAL_FORMERS_STATE;"SOURCE_FUELED_HISTORY_ACTUAL_FORMERS_CALLS",SOURCE_FUELED_HISTORY_ACTUAL_FORMERS_CALLS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[FUELED HISTORY FORMER FOUNDATION VERIFIED] %s\n%!" name)source_fueled_history_formers_theorems;;
