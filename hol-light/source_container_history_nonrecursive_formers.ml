(* Full prior history supplies the temporary available checker services. *)
open Con_leche;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_nonrecursive_former_history;;
let SOURCE_CONTAINER_HISTORY_NONRECURSIVE_FORMERS_STATE = prove
 (`!S cval ds r pins base p isRec out cvs p1 ctx hs cr css sorts mode outs st iws.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\
   (!phi. source_callsSound S cval(source_flattenEnv base)phi r) /\
   source_checkFullFold r pins source_fullEmpty ds=INR base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   source_containerAvailableHistoryState S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC(SPEC_ALL SOURCE_CONTAINER_NONRECURSIVE_FORMERS_HISTORY) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE_AVAILABLE]);;
let SOURCE_CONTAINER_HISTORY_NONRECURSIVE_FORMERS_STATE_CORE = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   !phi. source_callsSound S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out phi(source_core mode)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC(SPEC_ALL SOURCE_CONTAINER_NONRECURSIVE_FORMERS_HISTORY_CORE) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE_AVAILABLE]);;
let source_container_history_nonrecursive_formers_theorems=["SOURCE_CONTAINER_HISTORY_NONRECURSIVE_FORMERS_STATE",SOURCE_CONTAINER_HISTORY_NONRECURSIVE_FORMERS_STATE;"SOURCE_CONTAINER_HISTORY_NONRECURSIVE_FORMERS_STATE_CORE",SOURCE_CONTAINER_HISTORY_NONRECURSIVE_FORMERS_STATE_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[HISTORY FORMER FOUNDATION VERIFIED] %s\n%!" name)source_container_history_nonrecursive_formers_theorems;;
