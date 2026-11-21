(* Positive index packing retains the actual source former type at every
   universe valuation. Constructor payloads still use the checked source
   sort, including the proof point precisely in the Prop case. *)
open Con_leche;;
open Source_positive_index_packing;;
open Source_accepted_former_model;;
let SOURCE_POSITIVE_FORMER_MODEL = prove
 (`!S cval env r p isRec out cvs p1 ctx hs fields results.
   SetTheory S /\ GradedEnvModel S env cval /\ (!phi. source_callsSound S cval env phi r) /\
   source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) ==>
   GradedEnvModel S out(source_acceptedFormerReadings S cval env ctx source_positiveIndexLevels fields results cvs) /\
   GradedTransfer S cval env(source_acceptedFormerReadings S cval env ctx source_positiveIndexLevels fields results cvs)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_ACCEPTED_FORMER_MODEL THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`p1:source_block_shape`;`hs:kexpr list`] THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_POSITIVE_PACKING_PAYLOAD = prove
 (`!S cval env ctx p outs phi m j xs.
   source_lfpInjection(source_recordedLfpData S cval env ctx source_positiveIndexLevels p outs)phi m j xs=
   if Level_eval phi(source_ctxSort ctx)=0 then st_pt S else
    c_inj(st_core S)j(source_mkTower S(APPEND xs[st_pt S]))`,
  REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_INJECTION;SOURCE_INJECTION;SOURCE_TUP_W]);;
let source_positive_former_model_theorems=[
 "SOURCE_POSITIVE_FORMER_MODEL",SOURCE_POSITIVE_FORMER_MODEL;
 "SOURCE_POSITIVE_PACKING_PAYLOAD",SOURCE_POSITIVE_PACKING_PAYLOAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVE FORMER MODEL VERIFIED] %s\n%!" name)source_positive_former_model_theorems;;
