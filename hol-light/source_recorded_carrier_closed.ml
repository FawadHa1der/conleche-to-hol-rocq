(* Syntactic nonrecursion transports the actual checked field bounds from
   the carrier's satisfying context to every tuple used in its construction. *)
open Con_leche;;
open Source_recorded_operator_bounds;;
let SOURCE_RECORDED_FIELD_CLOSED = prove
 (`!ctx p outs m j fs. source_ctxNames ctx=source_memberNames p /\ m<LENGTH(source_ctxNames ctx) /\
   ALL2(ALL2(source_ctorRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)))
     (MAP source_ms_ctors(source_bs_members p))outs /\ source_nthOption(source_recordedFields ctx p outs m)j=SOME fs ==>
   source_teleNoHoles(source_closedHoles(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0))fs /\
   ALL(source_noHoles(source_afterHoles(source_closedHoles(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0))fs))
     (source_getDefault(source_recordedResults ctx p outs m)j[])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL2(source_ctorRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0))
    (source_ms_ctors(source_blockMemberAt p m))(source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[])` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTOR_RELATION_AT THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`source_ms_ctors(source_blockMemberAt p m)`;`source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[]`;
    `source_hiAt ctx 0`;`source_ctxNumParams ctx`;`source_hiAt ctx 0`;`j:num`;`fs:kexpr list`]SOURCE_CTOR_ROW_AT) THEN
  REWRITE_TAC[SOURCE_RECORDED_RESULTS;SOURCE_BOUNDED_CTOR_RESULTS;EQT_INTRO(ASSUME `m<LENGTH(source_ctxNames ctx)`)] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    UNDISCH_TAC `source_nthOption(source_recordedFields ctx p outs m)j=SOME fs` THEN
    REWRITE_TAC[SOURCE_RECORDED_FIELDS;SOURCE_BOUNDED_CTOR_FIELDS;EQT_INTRO(ASSUME `m<LENGTH(source_ctxNames ctx)`);SOURCE_HI_AT;ADD_CLAUSES];
    REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES]]);;
let SOURCE_RECORDED_BOUNDS_ALL_TUPLES = prove
 (`!S cval env phi ctx rho values iws p outs.
   source_ctxNames ctx=source_memberNames p /\
   ALL2(ALL2(source_ctorRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)))
     (MAP source_ms_ctors(source_bs_members p))outs /\
   (!m j fs. m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p outs m)j=SOME fs /\
     ~(Level_eval phi(source_ctxSort ctx)=0) ==>
     source_fieldBounds S cval env phi(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)
       (Level_eval phi(source_ctxSort ctx))fs) ==>
   !x m j fs. m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p outs m)j=SOME fs /\
     ~(Level_eval phi(source_ctxSort ctx)=0) ==>
     source_fieldBounds S cval env phi(source_acceptedFrame S cval env phi ctx rho values(iws phi)x)
       (Level_eval phi(source_ctxSort ctx))fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_NO_HOLES_FIELD_BOUNDS THEN
  MAP_EVERY EXISTS_TAC[`source_closedHoles(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)`;
    `source_recordedCarrierFrame S cval env phi ctx rho values iws p outs`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_RECORDED_FIELD_CLOSED];
    REWRITE_TAC[SOURCE_RECORDED_CARRIER_FRAME_EXACT;SOURCE_HI_AT;ADD_CLAUSES;SOURCE_ACCEPTED_FRAMES_AGREE];
    ASM_MESON_TAC[]]);;
let SOURCE_RECORDED_CARRIER_CLOSED = prove
 (`!S cval env phi ctx rho values iws p outs. SetTheory S /\ source_ctxNames ctx=source_memberNames p /\
   ALL2(ALL2(source_ctorRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)))
     (MAP source_ms_ctors(source_bs_members p))outs /\
   (!m j fs. m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p outs m)j=SOME fs /\
     ~(Level_eval phi(source_ctxSort ctx)=0) ==>
     source_fieldBounds S cval env phi(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)
       (Level_eval phi(source_ctxSort ctx))fs) ==>
   ?l. c_isClosedTuple(st_core S)(Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))
    (source_acceptedIndexSpace S cval env phi ctx rho values(iws phi))
    (source_ctorOperator S cval env phi(Level_eval phi(source_ctxSort ctx))(iws phi)
     (source_acceptedIndexSpace S cval env phi ctx rho values(iws phi))
     (source_acceptedFrame S cval env phi ctx rho values(iws phi))(source_recordedFields ctx p outs)(source_recordedResults ctx p outs))l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
    `rho:num->V`;`values:V list`;`iws:(kname->num)->num->num`;`p:source_block_shape`;
    `outs:((source_nest_kind list#kexpr)list)list`]SOURCE_RECORDED_BOUNDS_ALL_TUPLES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MATCH_MP_TAC SOURCE_NONRECURSIVE_CLOSED THEN
  EXISTS_TAC `source_closedHoles(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES] THEN MESON_TAC[SOURCE_ACCEPTED_FRAMES_AGREE];
    ASM_MESON_TAC[SOURCE_RECORDED_FIELD_CLOSED];
    ASM_MESON_TAC[]]);;
let source_recorded_carrier_closed_theorems=[
 "SOURCE_RECORDED_FIELD_CLOSED",SOURCE_RECORDED_FIELD_CLOSED;
 "SOURCE_RECORDED_BOUNDS_ALL_TUPLES",SOURCE_RECORDED_BOUNDS_ALL_TUPLES;
 "SOURCE_RECORDED_CARRIER_CLOSED",SOURCE_RECORDED_CARRIER_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECORDED CARRIER CLOSED VERIFIED] %s\n%!" name)source_recorded_carrier_closed_theorems;;
