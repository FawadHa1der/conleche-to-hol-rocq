(* The recorded field bounds discharge all primitive fixed-point premises;
   members decompose into precisely the recorded normalized payloads. *)
open Con_leche;;
open Source_carrier_members;;
open Source_recorded_constructor;;
let SOURCE_RECORDED_CARRIER_MEMBERS = prove
 (`!S cval env phi ctx rho values iws p outs m idx z. SetTheory S /\ source_ctxNames ctx=source_memberNames p /\
   ALL2(ALL2(source_ctorRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)))
     (MAP source_ms_ctors(source_bs_members p))outs /\
   (!m j fs. m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p outs m)j=SOME fs /\
     ~(Level_eval phi(source_ctxSort ctx)=0) ==>
     source_fieldBounds S cval env phi(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)
       (Level_eval phi(source_ctxSort ctx))fs) /\
   m<LENGTH(source_ctxNames ctx) /\ st_mem S idx(source_acceptedIndexSpace S cval env phi ctx rho values(iws phi)m) ==>
   (st_mem S z(st_app S(source_acceptedCarrier S cval env phi ctx rho values(iws phi)
      (source_recordedFields ctx p outs)(source_recordedResults ctx p outs)m)idx) <=>
    ?j fs xs. source_nthOption(source_recordedFields ctx p outs m)j=SOME fs /\
     source_spineFit S cval env phi(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)fs xs /\
     source_indexValue S cval env phi(iws phi m)
       (source_consValues xs(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs))
       (source_getDefault(source_recordedResults ctx p outs m)j[])=idx /\
     z=source_injection S(Level_eval phi(source_ctxSort ctx))j xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_RECORDED_CARRIER_FRAME_EXACT;SOURCE_ACCEPTED_CARRIER] THEN
  MATCH_MP_TAC SOURCE_CARRIER_MEMBERS THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_RECORDED_CARRIER_CLOSED];
    REWRITE_TAC[GSYM(ASSUME `source_ctxNames ctx=source_memberNames p`)] THEN MATCH_MP_TAC SOURCE_RECORDED_OPERATOR_MONO THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM(ASSUME `source_ctxNames ctx=source_memberNames p`)] THEN MATCH_MP_TAC SOURCE_RECORDED_OPERATOR_MAPS THEN ASM_REWRITE_TAC[]]);;
let source_recorded_carrier_members_theorems=["SOURCE_RECORDED_CARRIER_MEMBERS",SOURCE_RECORDED_CARRIER_MEMBERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECORDED CARRIER MEMBERS VERIFIED] %s\n%!" name)source_recorded_carrier_members_theorems;;
