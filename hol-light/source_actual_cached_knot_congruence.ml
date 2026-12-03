(* Fuel induction for exact CoreC.coreKnotI observation. The two calls
   execute the same memo wrappers and return identical errors or complete
   value/state pairs, including the independent eager recursion. *)
open Con_leche;;
open Source_actual_cached_knot;;
open Source_cached_core_congruence;;
open Source_indexed_worker_twins;;
let SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE = prove
 (`!fuel left right mode.source_cachedReadEq left right ==>
   source_actualCachedKnot fuel mode left=source_actualCachedKnot fuel mode right`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_KNOT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!m.source_actualCachedKnot n m left=source_actualCachedKnot n m right`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_READ_EQ];ALL_TAC] THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_CORE_BODY_VIEW_CONGRUENCE;SOURCE_CACHED_WHNF_BODY_VIEW_CONGRUENCE;
    SOURCE_CACHED_INFER_BODY_VIEW_CONGRUENCE;SOURCE_CACHED_INFER_IO_BODY_VIEW_CONGRUENCE;
    SOURCE_CACHED_DEFEQ_BODY_VIEW_CONGRUENCE]) THEN
  ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_KNOT]);;
let SOURCE_ACTUAL_CACHED_TWIN_KNOT = prove
 (`!fuel mode left right.source_indexedTwin left right ==>
   source_actualCachedKnot fuel mode left=source_actualCachedKnot fuel mode right`,
  MESON_TAC[SOURCE_INDEXED_TWIN;SOURCE_INDEXED_TWIN_TABLE;
    SOURCE_CACHED_READ_EQ;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_WORKER_KNOT = prove
 (`!fuel mode B slots fe.source_indexedBelow fe /\ source_indexedViewAgrees B slots fe ==>
   source_actualCachedKnot fuel mode(source_indexedWorkerView B slots(source_indexedVisible fe))=
    source_actualCachedKnot fuel mode fe`,
  MESON_TAC[SOURCE_INDEXED_WORKER_TWIN;SOURCE_ACTUAL_CACHED_TWIN_KNOT]);;
let source_actual_cached_knot_congruence_theorems=[
 "SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE",SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_TWIN_KNOT",SOURCE_ACTUAL_CACHED_TWIN_KNOT;
 "SOURCE_ACTUAL_CACHED_WORKER_KNOT",SOURCE_ACTUAL_CACHED_WORKER_KNOT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED KNOT CONGRUENCE VERIFIED] %s\n%!" name)source_actual_cached_knot_congruence_theorems;;
