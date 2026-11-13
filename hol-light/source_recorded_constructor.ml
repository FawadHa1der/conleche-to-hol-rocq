(* The exact recorded nonrecursive operator is monotone and maps its tuple
   universe; its constructor injections therefore inhabit the concrete LFP. *)
open Con_leche;;
open Source_accepted_carrier_closed;;
let SOURCE_RECORDED_OPERATOR_MONO = prove
 (`!S cval env phi ctx rho values iws p outs. SetTheory S /\ source_ctxNames ctx=source_memberNames p /\
   ALL2(ALL2(source_ctorRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)))
     (MAP source_ms_ctors(source_bs_members p))outs ==>
   c_monoTuple(st_core S)(Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))
    (source_acceptedIndexSpace S cval env phi ctx rho values iws)
    (source_ctorOperator S cval env phi(Level_eval phi(source_ctxSort ctx))iws
     (source_acceptedIndexSpace S cval env phi ctx rho values iws)
     (source_acceptedFrame S cval env phi ctx rho values iws)(source_recordedFields ctx p outs)(source_recordedResults ctx p outs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_FIT_ACC_MONO THEN EXISTS_TAC `st_empty S` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_NO_HOLES_FIT_ACC THEN
  EXISTS_TAC `source_closedHoles(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES] THEN MESON_TAC[SOURCE_ACCEPTED_FRAMES_AGREE];
    ASM_MESON_TAC[SOURCE_RECORDED_FIELD_CLOSED]]);;
let SOURCE_RECORDED_OPERATOR_MAPS = prove
 (`!S cval env phi ctx rho values iws p outs. SetTheory S /\ source_ctxNames ctx=source_memberNames p /\
   ALL2(ALL2(source_ctorRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)))
     (MAP source_ms_ctors(source_bs_members p))outs /\
   (!m j fs. m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p outs m)j=SOME fs /\
     ~(Level_eval phi(source_ctxSort ctx)=0) ==>
     source_fieldBounds S cval env phi(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)
       (Level_eval phi(source_ctxSort ctx))fs) ==>
   c_mapsTuple(st_core S)(Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))
    (source_acceptedIndexSpace S cval env phi ctx rho values(iws phi))
    (source_ctorOperator S cval env phi(Level_eval phi(source_ctxSort ctx))(iws phi)
     (source_acceptedIndexSpace S cval env phi ctx rho values(iws phi))
     (source_acceptedFrame S cval env phi ctx rho values(iws phi))(source_recordedFields ctx p outs)(source_recordedResults ctx p outs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
    `rho:num->V`;`values:V list`;`iws:(kname->num)->num->num`;`p:source_block_shape`;
    `outs:((source_nest_kind list#kexpr)list)list`]SOURCE_RECORDED_BOUNDS_ALL_TUPLES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN MATCH_MP_TAC SOURCE_OPERATOR_MAPS THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_RECORDED_CONSTRUCTOR_MEMBER = prove
 (`!S cval env phi ctx rho values iws p outs m idx j fs xs. SetTheory S /\ source_ctxNames ctx=source_memberNames p /\
   ALL2(ALL2(source_ctorRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)))
     (MAP source_ms_ctors(source_bs_members p))outs /\
   (!m j fs. m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p outs m)j=SOME fs /\
     ~(Level_eval phi(source_ctxSort ctx)=0) ==>
     source_fieldBounds S cval env phi(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)
       (Level_eval phi(source_ctxSort ctx))fs) /\
   m<LENGTH(source_ctxNames ctx) /\ st_mem S idx(source_acceptedIndexSpace S cval env phi ctx rho values(iws phi)m) /\
   source_ctorFitsAt S cval env phi(iws phi)(source_acceptedFrame S cval env phi ctx rho values(iws phi))
    (source_recordedFields ctx p outs)(source_recordedResults ctx p outs)
    (source_acceptedCarrier S cval env phi ctx rho values(iws phi)(source_recordedFields ctx p outs)(source_recordedResults ctx p outs))m idx j fs xs ==>
   st_mem S(source_injection S(Level_eval phi(source_ctxSort ctx))j xs)
    (st_app S(source_acceptedCarrier S cval env phi ctx rho values(iws phi)(source_recordedFields ctx p outs)(source_recordedResults ctx p outs)m)idx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
    `rho:num->V`;`values:V list`;`iws:(kname->num)->num->num`;`p:source_block_shape`;
    `outs:((source_nest_kind list#kexpr)list)list`]SOURCE_RECORDED_BOUNDS_ALL_TUPLES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_ACCEPTED_CARRIER]) THEN REWRITE_TAC[SOURCE_ACCEPTED_CARRIER] THEN
  MATCH_MP_TAC SOURCE_NONRECURSIVE_CONSTRUCTOR THEN
  MAP_EVERY EXISTS_TAC[`source_closedHoles(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)`;`fs:kexpr list`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES] THEN MESON_TAC[SOURCE_ACCEPTED_FRAMES_AGREE];
    ASM_MESON_TAC[SOURCE_RECORDED_FIELD_CLOSED];ASM_MESON_TAC[]]);;
let source_recorded_constructor_theorems=[
 "SOURCE_RECORDED_OPERATOR_MONO",SOURCE_RECORDED_OPERATOR_MONO;
 "SOURCE_RECORDED_OPERATOR_MAPS",SOURCE_RECORDED_OPERATOR_MAPS;
 "SOURCE_RECORDED_CONSTRUCTOR_MEMBER",SOURCE_RECORDED_CONSTRUCTOR_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECORDED CONSTRUCTOR VERIFIED] %s\n%!" name)source_recorded_constructor_theorems;;
