(* The concrete finite constructor rows supply operator constancy. The
   unused rows are empty, so the total operator needs no outside-class oracle. *)
open Con_leche;;
open Source_constructor_rows;;
open Source_constant_operator;;
let SOURCE_BOUNDED_CTOR_FIELDS = new_definition
 `source_boundedCtorFields d k cs outs m=if m<k then source_ctorFields d(cs m)(outs m) else []`;;
let SOURCE_BOUNDED_CTOR_RESULTS = new_definition
 `source_boundedCtorResults d k cs outs m=if m<k then source_ctorResults d(cs m)(outs m) else []`;;
let SOURCE_BOUNDED_CTOR_ROW_CLOSED = prove
 (`!d lo hi k cs outs m j fs.
   (!m. m<k ==> ALL2(source_ctorRecordClosed d lo hi)(cs m)(outs m)) /\
   source_nthOption(source_boundedCtorFields d k cs outs m)j=SOME fs ==>
   source_teleNoHoles(source_closedHoles d lo hi)fs /\
   ALL(source_noHoles(source_afterHoles(source_closedHoles d lo hi)fs))
    (source_getDefault(source_boundedCtorResults d k cs outs m)j[])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BOUNDED_CTOR_FIELDS;SOURCE_BOUNDED_CTOR_RESULTS] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN;LENGTH;LT] THEN
  STRIP_TAC THEN MATCH_MP_TAC SOURCE_CTOR_ROW_AT THEN ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN ASM_MESON_TAC[]);;
let SOURCE_RECORDED_OPERATOR_CONSTANT = prove
 (`!S cval env phi w iws indices frame d lo hi k cs outs.
   SetTheory S /\ (!x y. source_agreeOff(source_closedHoles d lo hi)(frame x)(frame y)) /\
   (!m. m<k ==> ALL2(source_ctorRecordClosed d lo hi)(cs m)(outs m)) ==>
   !x y m. source_ctorOperator S cval env phi w iws indices frame
      (source_boundedCtorFields d k cs outs)(source_boundedCtorResults d k cs outs)x m=
    source_ctorOperator S cval env phi w iws indices frame
      (source_boundedCtorFields d k cs outs)(source_boundedCtorResults d k cs outs)y m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_NO_HOLES_OPERATOR_CONSTANT THEN
  EXISTS_TAC `source_closedHoles d lo hi` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_BOUNDED_CTOR_ROW_CLOSED THEN ASM_REWRITE_TAC[]);;
let SOURCE_RECORDED_ACCEPTED_OPERATOR = prove
 (`!S cval env phi ctx base values iws cs outs.
   SetTheory S /\ (!m. m<LENGTH(source_ctxNames ctx) ==>
    ALL2(source_ctorRecordClosed(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(source_ctxNumParams ctx)
      (source_ctxNumParams ctx+LENGTH(source_ctxNames ctx)))(cs m)(outs m)) ==>
   !x y m. source_ctorOperator S cval env phi(Level_eval phi(source_ctxSort ctx))iws
      (source_acceptedIndexSpace S cval env phi ctx base values iws)
      (source_acceptedFrame S cval env phi ctx base values iws)
      (source_boundedCtorFields(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)
      (source_boundedCtorResults(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)x m=
    source_ctorOperator S cval env phi(Level_eval phi(source_ctxSort ctx))iws
      (source_acceptedIndexSpace S cval env phi ctx base values iws)
      (source_acceptedFrame S cval env phi ctx base values iws)
      (source_boundedCtorFields(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)
      (source_boundedCtorResults(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)y m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RECORDED_OPERATOR_CONSTANT THEN
  MAP_EVERY EXISTS_TAC[`source_ctxNumParams ctx`;`source_ctxNumParams ctx+LENGTH(source_ctxNames ctx)`] THEN
  ASM_REWRITE_TAC[SOURCE_ACCEPTED_FRAMES_AGREE]);;
let SOURCE_BOUNDED_NULLARY_FIELDS = prove
 (`!d k cs outs m cv q. m<k /\ cs m=[cv,0] /\ outs m=[q] ==>
   source_boundedCtorFields d k cs outs m=[[]]`,
  SIMP_TAC[SOURCE_BOUNDED_CTOR_FIELDS;SOURCE_CTOR_SINGLE_ZERO_ROW]);;
let source_constructor_family_theorems=[
 "SOURCE_BOUNDED_CTOR_ROW_CLOSED",SOURCE_BOUNDED_CTOR_ROW_CLOSED;
 "SOURCE_RECORDED_OPERATOR_CONSTANT",SOURCE_RECORDED_OPERATOR_CONSTANT;
 "SOURCE_RECORDED_ACCEPTED_OPERATOR",SOURCE_RECORDED_ACCEPTED_OPERATOR;
 "SOURCE_BOUNDED_NULLARY_FIELDS",SOURCE_BOUNDED_NULLARY_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CONSTRUCTOR FAMILY VERIFIED] %s\n%!" name)source_constructor_family_theorems;;
