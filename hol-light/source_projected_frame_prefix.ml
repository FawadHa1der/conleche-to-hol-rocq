(* All canonical member-prefix equations are supplied by the actual accepted
   block and its parameter agreement at the projected universe valuation. *)
open Con_leche;;
open Source_projected_member_application;;
let SOURCE_PROJECTED_RECORDED_FRAME_PREFIX = prove
 (`!S cval env r p isRec out cvs p1 ctx hs first iws outs phi values.
   SetTheory S /\ source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_nthOption cvs 0=SOME first /\
   source_callsSound S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))r /\
   source_spineFit S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))(\i. st_empty S)
    (source_formerParameters(source_bs_nP p)first)values ==>
   !c m. source_findIndex c(source_ctxNames ctx)=SOME m ==>
    spine_apps S(interp S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out
     (EConst c(MAP LParam(source_ctxLps ctx)))(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))
     (source_recordedCarrierFrame S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))
       ctx(\i. st_empty S)values iws p1 outs))
     (list_of_seq(\i. source_recordedCarrierFrame S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))
       ctx(\i. st_empty S)values iws p1 outs(source_hiAt ctx 0-1-i))(source_ctxNumParams ctx))=
    source_recordedCarrierFrame S cval env(Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)))
       ctx(\i. st_empty S)values iws p1 outs(source_hiAt ctx 0-1-(source_ctxNumParams ctx+m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RECORDED_FRAME_PREFIX THEN CONJ_TAC THENL
   [SUBGOAL_THEN `MEM(first:constant_val)cvs` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_BLOCK_INDS_PARAMETERS_LENGTH;SOURCE_ACCEPTED_CONTEXT_LAYOUT];
    REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_RECORDED_PROJECTED_MEMBER_APP THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`hs:kexpr list`;`first:constant_val`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_RECORDED_MEMBER_VALUES = new_definition
 `source_recordedMemberValues S cval env phi ctx rho values iws p outs=
   source_memberHoles S cval env phi(source_consValues values rho)(LENGTH(source_ctxNames ctx))(source_contextIndices ctx)(iws phi)
    (source_acceptedCarrier S cval env phi ctx rho values(iws phi)(source_recordedFields ctx p outs)(source_recordedResults ctx p outs))`;;
let SOURCE_RECORDED_MEMBER_VALUES_LENGTH = prove
 (`!S cval env phi ctx rho values iws p outs.
   LENGTH(source_recordedMemberValues S cval env phi ctx rho values iws p outs)=LENGTH(source_ctxNames ctx)`,
  REWRITE_TAC[SOURCE_RECORDED_MEMBER_VALUES;SOURCE_MEMBER_HOLES_LENGTH]);;
let SOURCE_RECORDED_FRAME_VALUES = prove
 (`!S cval env phi ctx rho values iws p outs.
   source_recordedCarrierFrame S cval env phi ctx rho values iws p outs=
   source_consValues(source_recordedMemberValues S cval env phi ctx rho values iws p outs)(source_consValues values rho)`,
  REWRITE_TAC[SOURCE_RECORDED_MEMBER_VALUES;SOURCE_RECORDED_CARRIER_FRAME_EXACT;SOURCE_ACCEPTED_FRAME]);;
let source_projected_frame_prefix_theorems=[
 "SOURCE_PROJECTED_RECORDED_FRAME_PREFIX",SOURCE_PROJECTED_RECORDED_FRAME_PREFIX;
 "SOURCE_RECORDED_MEMBER_VALUES_LENGTH",SOURCE_RECORDED_MEMBER_VALUES_LENGTH;
 "SOURCE_RECORDED_FRAME_VALUES",SOURCE_RECORDED_FRAME_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTED FRAME PREFIX VERIFIED] %s\n%!" name)source_projected_frame_prefix_theorems;;
