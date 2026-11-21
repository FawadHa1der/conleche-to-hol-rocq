(* The successful former checker supplies the root restoration equations
   and the root context at the concrete installed carrier valuation. *)
open Con_leche;;
open Source_root_readback_identity;;
open Source_projected_frame_prefix;;
open Source_resolution_root;;
open Source_former_context_transfer;;
open Source_nonrecursive_former_install;;
open Source_recorded_operator_bounds;;
open Source_positivity_readback_context;;
let SOURCE_INSTALLED_ROOT_READBACK_SELF = prove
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
   source_recordedCarrierFrame S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))
      ctx(\i. st_empty S)values iws p1 outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_READBACK;LENGTH] THEN
  MATCH_MP_TAC SOURCE_ROOT_READBACK_SELF THEN EXISTS_TAC `hs:kexpr list` THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_NAMES;SOURCE_ACCEPTED_CONTEXT_LAYOUT];
    MATCH_MP_TAC SOURCE_SCOPED_FORMER_BINDINGS THEN MAP_EVERY EXISTS_TAC
     [`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`] THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY];
    MATCH_MP_TAC SOURCE_PROJECTED_RECORDED_FRAME_PREFIX THEN MAP_EVERY EXISTS_TAC
     [`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`hs:kexpr list`;`first:constant_val`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_INSTALLED_ROOT_READBACK_CONTEXT = prove
 (`!S cval env r p isRec out cvs p1 ctx hs first iws outs phi values.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!psi. source_callsSound S cval env psi r) /\ source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_nthOption cvs 0=SOME first /\
   source_spineFit S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))(\i. st_empty S)
    (source_formerParameters(source_bs_nP p)first)values ==>
   GSat S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out
    (source_variableContext(APPEND(source_ctxParams ctx)hs))
    (Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))
    (source_posReadback S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out
     (Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))ctx[](source_hiAt ctx 0)
     (source_recordedCarrierFrame S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))
       ctx(\i. st_empty S)values iws p1 outs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`p:source_block_shape`;
    `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `first:constant_val`;`iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`;
    `phi:kname->num`;`values:V list`]SOURCE_INSTALLED_ROOT_READBACK_SELF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS;SOURCE_RECORDED_CARRIER_FRAME_EXACT;SOURCE_RECORDED_FIELDS;SOURCE_RECORDED_RESULTS] THEN
  MATCH_MP_TAC SOURCE_INSTALLED_FORMER_CARRIER_CONTEXT THEN MAP_EVERY EXISTS_TAC
   [`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`p1:source_block_shape`;`first:constant_val`] THEN ASM_REWRITE_TAC[]);;
let source_installed_root_readback_theorems=[
 "SOURCE_INSTALLED_ROOT_READBACK_SELF",SOURCE_INSTALLED_ROOT_READBACK_SELF;
 "SOURCE_INSTALLED_ROOT_READBACK_CONTEXT",SOURCE_INSTALLED_ROOT_READBACK_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INSTALLED ROOT READBACK VERIFIED] %s\n%!" name)source_installed_root_readback_theorems;;
