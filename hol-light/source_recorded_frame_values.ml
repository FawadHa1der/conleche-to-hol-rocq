(* Concrete parameter and member slots in the original recorded carrier
   frame; these are the exact slots used by canonical crest replacement. *)
open Con_leche;;
open Source_prefix_values;;
open Source_recorded_operator_bounds;;
let SOURCE_RECORDED_FRAME_MEMBER = prove
 (`!S cval env phi ctx rho values iws p outs m. m<LENGTH(source_ctxNames ctx) ==>
   source_recordedCarrierFrame S cval env phi ctx rho values iws p outs
    (source_hiAt ctx 0-1-(source_ctxNumParams ctx+m))=
   source_acceptedFormerAt S cval env phi ctx rho values(iws phi)
     (source_recordedFields ctx p outs)(source_recordedResults ctx p outs)m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_RECORDED_CARRIER_FRAME_EXACT;SOURCE_ACCEPTED_FRAME;SOURCE_ACCEPTED_FORMER_AT;SOURCE_HI_AT;ADD_CLAUSES] THEN
  MATCH_MP_TAC SOURCE_MEMBER_HOLES_AT THEN ASM_REWRITE_TAC[]);;
let SOURCE_RECORDED_FRAME_PARAMETERS = prove
 (`!S cval env phi ctx rho values iws p outs. LENGTH values=source_ctxNumParams ctx ==>
   list_of_seq(\i. source_recordedCarrierFrame S cval env phi ctx rho values iws p outs(source_hiAt ctx 0-1-i))
     (source_ctxNumParams ctx)=values`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`values:V list`;
    `source_memberHoles S cval env phi(source_consValues values rho)(LENGTH(source_ctxNames ctx))(source_contextIndices ctx)(iws phi)
      (source_acceptedCarrier S cval env phi ctx rho values(iws phi)(source_recordedFields ctx p outs)(source_recordedResults ctx p outs))`;
    `rho:num->V`;`source_ctxNumParams ctx`]SOURCE_PREFIX_PARAMETER_VALUES) THEN
  ASM_REWRITE_TAC[SOURCE_MEMBER_HOLES_LENGTH;SOURCE_RECORDED_CARRIER_FRAME_EXACT;SOURCE_ACCEPTED_FRAME;SOURCE_HI_AT;ADD_CLAUSES]);;
let SOURCE_RECORDED_FRAME_PREFIX = prove
 (`!S cval env next out phi ctx rho values iws p outs us.
   LENGTH values=source_ctxNumParams ctx /\
   (!c m. source_findIndex c(source_ctxNames ctx)=SOME m ==>
    spine_apps S(interp S next out(EConst c us)phi rho)values=
     source_acceptedFormerAt S cval env phi ctx rho values(iws phi)
       (source_recordedFields ctx p outs)(source_recordedResults ctx p outs)m) ==>
   !c m. source_findIndex c(source_ctxNames ctx)=SOME m ==>
    spine_apps S(interp S next out(EConst c us)phi
      (source_recordedCarrierFrame S cval env phi ctx rho values iws p outs))
     (list_of_seq(\i. source_recordedCarrierFrame S cval env phi ctx rho values iws p outs(source_hiAt ctx 0-1-i))
       (source_ctxNumParams ctx))=
    source_recordedCarrierFrame S cval env phi ctx rho values iws p outs
      (source_hiAt ctx 0-1-(source_ctxNumParams ctx+m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `m<LENGTH(source_ctxNames ctx)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FIND_INDEX_BOUND];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_RECORDED_FRAME_PARAMETERS;SOURCE_RECORDED_FRAME_MEMBER] THEN
  SUBGOAL_THEN `interp S next out(EConst c us)phi(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)=
    interp S next out(EConst c us)phi rho` SUBST1_TAC THENL [REWRITE_TAC[interp];ASM_MESON_TAC[]]);;
let source_recorded_frame_values_theorems=[
 "SOURCE_RECORDED_FRAME_MEMBER",SOURCE_RECORDED_FRAME_MEMBER;
 "SOURCE_RECORDED_FRAME_PARAMETERS",SOURCE_RECORDED_FRAME_PARAMETERS;
 "SOURCE_RECORDED_FRAME_PREFIX",SOURCE_RECORDED_FRAME_PREFIX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECORDED FRAME VALUES VERIFIED] %s\n%!" name)source_recorded_frame_values_theorems;;
