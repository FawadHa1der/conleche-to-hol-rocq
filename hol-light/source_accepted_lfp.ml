(* The concrete least fixed point has a satisfying candidate context.
   Its carrier membership follows from the primitive tuple construction;
   constructor introduction still requires the proved operator laws. *)
open Con_leche;;
open Source_accepted_candidate;;
open Source_ctor_operator;;
open Source_hole_assignments;;
let SOURCE_ACCEPTED_INDEX_SPACE = new_definition
 `source_acceptedIndexSpace S cval env phi ctx base values iws = (\j.
   source_fieldTower S cval env phi(source_consValues values base)(iws j)(source_contextIndices ctx j))`;;
let SOURCE_ACCEPTED_FRAME = new_definition
 `source_acceptedFrame S cval env phi ctx base values iws X=
   source_consValues(source_memberHoles S cval env phi(source_consValues values base)
    (LENGTH(source_ctxNames ctx))(source_contextIndices ctx)iws X)(source_consValues values base)`;;
let SOURCE_ACCEPTED_CARRIER = new_definition
 `source_acceptedCarrier S cval env phi ctx base values iws fields results=
   source_ctorCarrier S cval env phi(Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))iws
    (source_acceptedIndexSpace S cval env phi ctx base values iws)
    (source_acceptedFrame S cval env phi ctx base values iws)fields results`;;
let SOURCE_ACCEPTED_CARRIER_TYPED = prove
 (`!S cval env phi ctx base values iws fields results. SetTheory S ==>
   c_inTupleSpace(st_core S)(Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))
    (source_acceptedIndexSpace S cval env phi ctx base values iws)
    (source_acceptedCarrier S cval env phi ctx base values iws fields results)`,
  REWRITE_TAC[SOURCE_ACCEPTED_CARRIER] THEN MESON_TAC[SOURCE_CARRIER_TYPED]);;
let SOURCE_ACCEPTED_CARRIER_CONTEXT = prove
 (`!S cval env phi r p isRec out cvs p1 first ctx hs base values iws fields results.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\ source_nthOption cvs 0=SOME first /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_spineFit S cval env phi base(source_formerParameters(source_bs_nP p)first)values ==>
   GSat S cval env(source_variableContext(APPEND(source_ctxParams ctx)hs))phi
    (source_acceptedFrame S cval env phi ctx base values iws
      (source_acceptedCarrier S cval env phi ctx base values iws fields results))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_ACCEPTED_FRAME] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
   `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`first:constant_val`;
   `ctx:source_nest_ctx`;`hs:kexpr list`;`base:num->V`;`values:V list`;`iws:num->num`;
   `source_acceptedCarrier S cval env phi ctx base values iws fields results`] SOURCE_ACCEPTED_CANDIDATE_CONTEXT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
   `base:num->V`;`values:V list`;`iws:num->num`;`fields:num->(kexpr list)list`;`results:num->(kexpr list)list`]
   SOURCE_ACCEPTED_CARRIER_TYPED) THEN ASM_REWRITE_TAC[SOURCE_ACCEPTED_INDEX_SPACE;ETA_AX]);;
let SOURCE_ACCEPTED_FRAMES_AGREE = prove
 (`!S cval env phi ctx base values iws X Y.
   source_agreeOff(source_closedHoles(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))
    (source_ctxNumParams ctx)(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx)))
    (source_acceptedFrame S cval env phi ctx base values iws X)
    (source_acceptedFrame S cval env phi ctx base values iws Y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACCEPTED_FRAME] THEN
  MATCH_MP_TAC SOURCE_PUSHED_HOLES_AGREE THEN REWRITE_TAC[SOURCE_MEMBER_HOLES_LENGTH]);;
let source_accepted_lfp_theorems = [
 "SOURCE_ACCEPTED_CARRIER_TYPED",SOURCE_ACCEPTED_CARRIER_TYPED;
 "SOURCE_ACCEPTED_CARRIER_CONTEXT",SOURCE_ACCEPTED_CARRIER_CONTEXT;
 "SOURCE_ACCEPTED_FRAMES_AGREE",SOURCE_ACCEPTED_FRAMES_AGREE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ACCEPTED LFP VERIFIED] %s\n%!" name)source_accepted_lfp_theorems;;
