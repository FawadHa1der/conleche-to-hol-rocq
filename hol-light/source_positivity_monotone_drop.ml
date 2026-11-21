(* Directed hole inclusion descends to the retained parameter depth.
   Root cache reuse removes both local binders and enclosing group holes. *)
open Con_leche;;
open Source_positivity_monotone_context;;
open Source_recursive_frame_shift;;
open Source_recursive_root_occurrences;;
open Source_stored_key_agreement;;
open Source_root_relation_drop;;
open Source_occurrence_monotone;;
open Source_hole_spines;;
let SOURCE_CLOSED_OCC_MONO_DROP = prove
 (`!S ctx prog d k rel.
   source_occMono S(source_closedOccurrence ctx prog(d+k))rel ==>
   source_occMono S(source_closedOccurrence ctx prog d)(source_dropRel k rel)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OCC_MONO] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`n:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_holeOn S rel(i+k)n` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_CLOSED_OCCURRENCE_ADD THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_HOLE_ON;SOURCE_DROP_REL;SOURCE_DROP_FRAME] THEN MESON_TAC[]]);;
let SOURCE_POS_MONO_CONTEXT_DROP = prove
 (`!S ctx prog d k rel.
   source_hiAt ctx(LENGTH prog)<=d /\ source_posMonoContext S ctx prog(d+k)rel ==>
   source_posMonoContext S ctx prog d(source_dropRel k rel)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_MONO_CONTEXT] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_DROP_REL_AGREES_OFF THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_CLOSED_OCC_MONO_DROP THEN ASM_REWRITE_TAC[]]);;
let SOURCE_POS_MONO_CONTEXT_ROOT = prove
 (`!S ctx prog k rel.
   source_posMonoContext S ctx prog(source_hiAt ctx 0+k)rel ==>
   source_posMonoContext S ctx [](source_hiAt ctx 0)(source_dropRel k rel)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_MONO_CONTEXT;LENGTH;LE_REFL] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `source_closedHoles(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))=
      source_closedHoles(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_CLOSED_HOLES_CLAMP THEN REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES] THEN
      MESON_TAC[LE_ADD;ADD_ASSOC];
      MP_TAC(SPECL[`rel:(num->V)->(num->V)->bool`;`source_hiAt ctx 0`;`source_ctxNumParams ctx`;
       `source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;`k:num`]SOURCE_DROP_REL_AGREES_OFF) THEN
      ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `source_occMono S(source_closedOccurrence ctx prog(source_hiAt ctx 0))(source_dropRel k rel)` MP_TAC THENL
     [MATCH_MP_TAC SOURCE_CLOSED_OCC_MONO_DROP THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SOURCE_OCC_MONO] THEN MESON_TAC[SOURCE_OCCURRENCE_BASE_EXTEND]]]);;
let source_positivity_monotone_drop_theorems=[
 "SOURCE_CLOSED_OCC_MONO_DROP",SOURCE_CLOSED_OCC_MONO_DROP;
 "SOURCE_POS_MONO_CONTEXT_DROP",SOURCE_POS_MONO_CONTEXT_DROP;
 "SOURCE_POS_MONO_CONTEXT_ROOT",SOURCE_POS_MONO_CONTEXT_ROOT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY MONOTONE DROP VERIFIED] %s\n%!" name)source_positivity_monotone_drop_theorems;;
