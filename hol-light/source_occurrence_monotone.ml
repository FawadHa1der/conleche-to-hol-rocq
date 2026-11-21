(* Directed inclusion is required only at the arities accepted by the
   positivity walk. It is stable when ordinary field binders are pushed. *)
open Con_leche;;
open Source_hole_spines;;
open Source_recursive_occurrence_slots;;
open Source_recursive_leaf_access;;
let SOURCE_OCC_MONO = new_definition
 `source_occMono S q rel <=> !i n. q i n ==> source_holeOn S rel i n`;;
let SOURCE_OCC_MONO_UNDER = prove
 (`!S cval env phi q rel A. source_occMono S q rel ==>
   source_occMono S(source_shiftOcc q)(source_underRel S cval env phi rel A)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OCC_MONO] THEN DISCH_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[SOURCE_SHIFT_OCC] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_HOLE_ON_UNDER THEN ASM_MESON_TAC[]);;
let SOURCE_CLOSED_OCC_MONO_UNDER = prove
 (`!S cval env phi ctx prog d rel A.
   source_hiAt ctx(LENGTH prog)<=d /\ source_occMono S(source_closedOccurrence ctx prog d)rel ==>
   source_occMono S(source_closedOccurrence ctx prog(SUC d))(source_underRel S cval env phi rel A)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_CLOSED_OCCURRENCE_SHIFT] THEN
  MATCH_MP_TAC SOURCE_OCC_MONO_UNDER THEN ASM_REWRITE_TAC[]);;
let SOURCE_FRAMED_HOLE_MONO = prove
 (`!S cval env phi ctx prog d rel nf i ty h.
   source_frame d nf /\ source_hiAt ctx(LENGTH prog)<=d /\
   source_agreesOff rel(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))) /\
   source_occMono S(source_closedOccurrence ctx prog d)rel /\
   getAppFn nf=EFVar i ty /\ source_nestHoleAt ctx prog i=SOME h /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a)(getAppArgs nf) /\
   LENGTH(getAppArgs nf)+LENGTH(source_keyArgs(source_holeKey h))=source_nestArity ctx(source_keyName(source_holeKey h)) ==>
   source_monoOn S cval env phi rel(source_readAt d nf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i<d` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_HOLE_RANGE;LTE_TRANS];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d nf=mkAppN(EBVar(d-1-i))(MAP(source_readAt d)(getAppArgs nf))` SUBST1_TAC THENL
   [GEN_REWRITE_TAC(LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
    ASM_REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN;ADD_CLAUSES];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_MONO_ON_HOLE_APP THEN CONJ_TAC THENL
   [REWRITE_TAC[LENGTH_MAP] THEN
    UNDISCH_TAC `source_occMono S(source_closedOccurrence ctx prog d)rel` THEN
    REWRITE_TAC[SOURCE_OCC_MONO] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SOURCE_CLOSED_OCCURRENCE_GUARD THEN EXISTS_TAC `h:source_nest_hole` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_FRAMED_ARGUMENTS_CONSTANT THEN
    MAP_EVERY EXISTS_TAC[`source_ctxNames ctx`;`source_ctxNumParams ctx`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`] THEN
    ASM_REWRITE_TAC[]]);;
let source_occurrence_monotone_theorems=[
 "SOURCE_OCC_MONO_UNDER",SOURCE_OCC_MONO_UNDER;
 "SOURCE_CLOSED_OCC_MONO_UNDER",SOURCE_CLOSED_OCC_MONO_UNDER;
 "SOURCE_FRAMED_HOLE_MONO",SOURCE_FRAMED_HOLE_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE OCCURRENCE MONOTONE VERIFIED] %s\n%!" name)source_occurrence_monotone_theorems;;
