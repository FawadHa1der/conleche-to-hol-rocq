(* Resetting a root-parameter container to the empty source stack keeps
   precisely the original member occurrences and their semantic relation. *)
open Con_leche;;
open Source_nested_telescope_context;;
open Source_stored_key_agreement;;
open Source_recursive_root_occurrences;;
let SOURCE_CLOSED_HOLES_CLAMP = prove
 (`!d lo hi. d<=hi ==> source_closedHoles d lo hi=source_closedHoles d lo d`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM;SOURCE_CLOSED_HOLES] THEN
  ASM_MESON_TAC[SOURCE_LAST_INDEX_BOUND;LTE_TRANS]);;
let SOURCE_OCCURRENCE_ROOT_RAISE = prove
 (`!ctx prog k i arity. source_closedOccurrence ctx [](source_hiAt ctx 0)i arity ==>
   source_closedOccurrence ctx prog(source_hiAt ctx 0+k)(i+k)arity`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_CLOSED_OCCURRENCE_ADD THEN
  MATCH_MP_TAC SOURCE_OCCURRENCE_BASE_EXTEND THEN ASM_REWRITE_TAC[]);;
let SOURCE_NESTED_RELATION_ROOT_DROP = prove
 (`!S ctx w prog k rel.
   source_nestedRelationFrame S ctx w prog(source_hiAt ctx 0+k)rel ==>
   source_nestedRelationFrame S ctx w [](source_hiAt ctx 0)(source_dropRel k rel)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NESTED_RELATION_FRAME;LENGTH] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LE_REFL] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `source_closedHoles(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))=
      source_closedHoles(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_CLOSED_HOLES_CLAMP THEN REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES] THEN MESON_TAC[LE_ADD;ADD_ASSOC];ALL_TAC] THEN
    MP_TAC(SPECL[`rel:(num->V)->(num->V)->bool`;`source_hiAt ctx 0`;`source_ctxNumParams ctx`;
      `source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;`k:num`]SOURCE_DROP_REL_AGREES_OFF) THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN REWRITE_TAC[SOURCE_OCC_PT_FREE;SOURCE_DROP_REL] THEN
    MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma':num->V`] THEN
    DISCH_THEN(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `rho':num->V` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY X_GEN_TAC[`i:num`;`vs:V list`] THEN DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_DROP_FRAME] THEN
    SUBGOAL_THEN `source_occPtFree S(source_closedOccurrence ctx prog(source_hiAt ctx 0+k))rel` MP_TAC THENL
     [ASM_MESON_TAC[];REWRITE_TAC[SOURCE_OCC_PT_FREE] THEN DISCH_THEN(MP_TAC o SPECL[`rho:num->V`;`rho':num->V`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL[`i+k`;`vs:V list`]) THEN ANTS_TAC THENL
       [MATCH_MP_TAC SOURCE_OCCURRENCE_ROOT_RAISE THEN ASM_REWRITE_TAC[];REWRITE_TAC[]]];
    MATCH_MP_TAC SOURCE_DROP_REL_SYMM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_DROP_REL_LEFT_REFL THEN ASM_REWRITE_TAC[]]);;
let source_root_relation_drop_theorems=[
 "SOURCE_CLOSED_HOLES_CLAMP",SOURCE_CLOSED_HOLES_CLAMP;
 "SOURCE_OCCURRENCE_ROOT_RAISE",SOURCE_OCCURRENCE_ROOT_RAISE;
 "SOURCE_NESTED_RELATION_ROOT_DROP",SOURCE_NESTED_RELATION_ROOT_DROP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ROOT RELATION DROP VERIFIED] %s\n%!" name)source_root_relation_drop_theorems;;
