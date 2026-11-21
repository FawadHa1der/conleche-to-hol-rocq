(* The root restoration proved from the actual former checker is exactly
   the stored-datum carrier frame consumed by concrete admissibility. *)
open Con_leche;;
open Source_installed_root_readback;;
open Source_recorded_lfp_data;;
open Source_recorded_operator_bounds;;
let SOURCE_INSTALLED_ROOT_STORED_FRAME = prove
 (`!S cval env r p isRec out cvs p1 ctx hs first iws outs phi values.
   SetTheory S /\ source_envScoped env /\ source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_nthOption cvs 0=SOME first /\
   source_callsSound S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))r /\
   source_spineFit S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))(\i. st_empty S)
    (source_formerParameters(source_bs_nP p)first)values ==>
   source_posReadback S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out
    (Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))ctx[](source_hiAt ctx 0)
    (source_recordedCarrierFrame S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))
      ctx(\i. st_empty S)values iws p1 outs)=
   source_lfpFrame S(source_recordedLfpData S cval env ctx iws p1 outs)
    (Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))(source_consValues values(\i. st_empty S))
    (source_lfpCarrier S(source_recordedLfpData S cval env ctx iws p1 outs)
     (Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))(source_consValues values(\i. st_empty S)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`p:source_block_shape`;
   `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
   `first:constant_val`;`iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`;
   `phi:kname->num`;`values:V list`]SOURCE_INSTALLED_ROOT_READBACK_SELF) THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_CARRIER;SOURCE_RECORDED_LFP_FRAME;SOURCE_RECORDED_CARRIER_FRAME_EXACT]);;
let source_installed_root_stored_frame_theorems=["SOURCE_INSTALLED_ROOT_STORED_FRAME",SOURCE_INSTALLED_ROOT_STORED_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INSTALLED ROOT STORED FRAME VERIFIED] %s\n%!" name)source_installed_root_stored_frame_theorems;;
