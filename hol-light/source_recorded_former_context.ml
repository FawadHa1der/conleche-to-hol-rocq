(* The concrete recorded carrier keeps the checked former model and its
   exact satisfying parameter/member context. *)
open Con_leche;;
open Source_recorded_crest_tail;;
let SOURCE_RECORDED_FORMERS_TRANSFER = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws outs.
   SetTheory S /\ GradedEnvModel S env cval /\ (!phi. source_callsSound S cval env phi r) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) ==>
   GradedEnvModel S out(source_recordedFormerReadings S cval env ctx iws p1 outs cvs) /\
   GradedTransfer S cval env(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN
  MATCH_MP_TAC SOURCE_ACCEPTED_FORMER_MODEL THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`p1:source_block_shape`;`hs:kexpr list`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_RECORDED_CARRIER_CONTEXT = prove
 (`!S cval env r p isRec out cvs p1 ctx hs first iws outs phi rho values.
   SetTheory S /\ GradedEnvModel S env cval /\ (!phi. source_callsSound S cval env phi r) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ source_nthOption cvs 0=SOME first /\
   source_spineFit S cval env phi rho(source_formerParameters(source_bs_nP p)first)values ==>
   GSat S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out
    (source_variableContext(APPEND(source_ctxParams ctx)hs))phi
    (source_recordedCarrierFrame S cval env phi ctx rho values iws p1 outs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS;SOURCE_RECORDED_CARRIER_FRAME] THEN
  MATCH_MP_TAC SOURCE_INSTALLED_FORMER_CARRIER_CONTEXT THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`p1:source_block_shape`;`first:constant_val`] THEN ASM_REWRITE_TAC[]);;
let source_recorded_former_context_theorems=[
 "SOURCE_RECORDED_FORMERS_TRANSFER",SOURCE_RECORDED_FORMERS_TRANSFER;
 "SOURCE_RECORDED_CARRIER_CONTEXT",SOURCE_RECORDED_CARRIER_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECORDED FORMER CONTEXT VERIFIED] %s\n%!" name)source_recorded_former_context_theorems;;
