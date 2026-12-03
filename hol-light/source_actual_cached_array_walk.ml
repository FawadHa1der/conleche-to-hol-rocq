(* Indexed finite-array traversals, with the array represented by its
   ordered contents. The loop index and the install accumulator's fold
   position are distinct. This is the source foldlM/toList refinement;
   it does not claim a physical array representation theorem. *)
open Con_leche;;
open Source_actual_cached_install_run;;
open Source_actual_cached_install_step;;
open Source_actual_cached_production;;
open Source_actual_cached_pending;;
open Source_cached_calls;;
open Source_split_install;;
let SOURCE_INDEXED_TAGGED_FOLD_N = new_recursive_definition num_RECURSION
 `(!j step (xs:B list) (p:A).source_indexedTaggedFoldN 0 j step xs p=INR p) /\
  (!n j step (xs:B list) (p:A).source_indexedTaggedFoldN(SUC n)j step xs p=
   source_splitTaggedBind(step p(EL j xs))
    (\next.source_indexedTaggedFoldN n(SUC j)step xs next))`;;
let SOURCE_TAGGED_LIST_FOLD = new_recursive_definition list_RECURSION
 `(!step (p:A).source_taggedListFold ([]:B list)step p=INR p) /\
  (!h t step (p:A).source_taggedListFold(CONS(h:B)t)step p=
   source_splitTaggedBind(step p h)(source_taggedListFold t step))`;;
let SOURCE_INDEXED_TAGGED_FOLD_SHIFT = prove
 (`!n j step (h:B) t (p:A).
   source_indexedTaggedFoldN n(SUC j)step(CONS h t)p=
   source_indexedTaggedFoldN n j step t p`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_INDEXED_TAGGED_FOLD_N;EL;TL]);;
let SOURCE_INDEXED_TAGGED_FOLD_LIST = prove
 (`!xs:B list. !step (p:A).
   source_indexedTaggedFoldN(LENGTH xs)0 step xs p=source_taggedListFold xs step p`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH;SOURCE_INDEXED_TAGGED_FOLD_N;SOURCE_TAGGED_LIST_FOLD;
    EL;HD;TL;SOURCE_INDEXED_TAGGED_FOLD_SHIFT]);;
let SOURCE_ACTUAL_CACHED_INSTALL_ARRAY = new_definition
 `source_actualCachedInstallArray fuel mode exclusive key pins ds p=
   source_indexedTaggedFoldN(LENGTH ds)0
    (source_actualCachedInstallDecl fuel mode exclusive key pins)ds p`;;
let SOURCE_ACTUAL_CACHED_INSTALL_ARRAY_FOLD = prove
 (`!ds fuel mode exclusive key pins p.
   source_actualCachedInstallArray fuel mode exclusive key pins ds p=
   source_actualCachedInstallFold ds fuel mode exclusive key pins p`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_INSTALL_ARRAY;SOURCE_INDEXED_TAGGED_FOLD_LIST] THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_TAGGED_LIST_FOLD;SOURCE_ACTUAL_CACHED_INSTALL_FOLD]);;
let SOURCE_ACTUAL_CACHED_INSTALL_ARRAY_RUN = prove
 (`!ds fuel mode exclusive key pins p out.
   source_actualCachedInstallArray fuel mode exclusive key pins ds p=INR out <=>
   source_actualCachedInstallRun fuel mode exclusive key pins ds p out`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_INSTALL_ARRAY_FOLD;SOURCE_ACTUAL_CACHED_INSTALL_RUN_FOLD]);;
let SOURCE_ACTUAL_CACHED_PENDING_STEP = new_definition
 `source_actualCachedPendingStep fuel mode exclusive key fe (unused:bool) pc=
   match source_actualCachedCheckPending fuel mode exclusive key fe pc source_cachedEmpty with
    INL err -> INL(err,source_splitPendingPos pc)
    | INR result -> INR T`;;
let SOURCE_ACTUAL_CACHED_PENDING_ARRAY_FOLD = prove
 (`!pcs fuel mode exclusive key fe.
   source_taggedListFold pcs(source_actualCachedPendingStep fuel mode exclusive key fe)T=
   source_actualCachedPendingList pcs fuel mode exclusive key fe`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_TAGGED_LIST_FOLD;SOURCE_ACTUAL_CACHED_PENDING_LIST];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TAGGED_LIST_FOLD;SOURCE_ACTUAL_CACHED_PENDING_STEP;
    SOURCE_ACTUAL_CACHED_PENDING_LIST] THEN
  STRUCT_CASES_TAC(ISPEC
   `source_actualCachedCheckPending fuel mode exclusive key fe h source_cachedEmpty`(cases "sum")) THEN
  ASM_REWRITE_TAC[SOURCE_SPLIT_TAGGED_BIND]);;
let source_actual_cached_array_walk_theorems=[
 "SOURCE_INDEXED_TAGGED_FOLD_SHIFT",SOURCE_INDEXED_TAGGED_FOLD_SHIFT;
 "SOURCE_INDEXED_TAGGED_FOLD_LIST",SOURCE_INDEXED_TAGGED_FOLD_LIST;
 "SOURCE_ACTUAL_CACHED_INSTALL_ARRAY_FOLD",SOURCE_ACTUAL_CACHED_INSTALL_ARRAY_FOLD;
 "SOURCE_ACTUAL_CACHED_INSTALL_ARRAY_RUN",SOURCE_ACTUAL_CACHED_INSTALL_ARRAY_RUN;
 "SOURCE_ACTUAL_CACHED_PENDING_ARRAY_FOLD",SOURCE_ACTUAL_CACHED_PENDING_ARRAY_FOLD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED ARRAY WALK VERIFIED] %s\n%!" name)source_actual_cached_array_walk_theorems;;
