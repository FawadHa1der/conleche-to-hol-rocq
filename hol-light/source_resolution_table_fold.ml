(* Actual table support persists through the unrestricted source dispatcher
   and arbitrary successful folds. No semantic callback is required. *)
open Con_leche;;
open Source_resolution_table_store;;
let SOURCE_BLOCK_PASS_TABLES_RESOLVED = prove
 (`!r fe p isRec q. source_fullTablesResolved fe /\ source_checkBlockPass r fe p isRec=INR q ==>
   source_fullTablesResolved(source_passEnv q)`,
  MESON_TAC[SOURCE_FULL_TABLES_RESOLVED_GROW;SOURCE_BLOCK_PASS_TABLES;SOURCE_BLOCK_PASS_PRESENT;SOURCE_NAMES_GROW_PRESENT]);;
let SOURCE_BLOCK_TAIL_TABLES_RESOLVED = prove
 (`!r block q result. source_fullTablesResolved(source_passEnv q) /\ source_checkBlockTail r block q=INR result ==>
   source_fullTablesResolved result`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_TAIL_RUN;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  (fun ((asl,w)as goal)->
   let args th=let f,xs=strip_comb(fst(dest_eq(concl th))) in
    if fst(dest_const f)="source_checkBlockTables" then xs else failwith "table run" in
   let ts=args(List.find(fun th->can args th)(List.map snd asl)) in
   MATCH_MP_TAC(SPECL[List.nth ts 1;List.nth ts 0;List.nth ts 2;`result:source_full_env`]SOURCE_BLOCK_TABLES_RESOLVED)goal) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FULL_SET_TABLES_RESOLVED THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[SOURCE_PRESENT_TRANS;SOURCE_BLOCK_CTORS_PRESENT;SOURCE_BLOCK_RECS_PRESENT]);;
let SOURCE_CHECK_BLOCK_TABLES_RESOLVED = prove
 (`!r fe block p result. source_fullTablesResolved fe /\ source_checkBlock r fe block p=INR result ==>
   source_fullTablesResolved result`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_RUN] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `source_fullTablesResolved(source_passEnv q)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]SOURCE_BLOCK_PASS_TABLES_RESOLVED) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`r:source_calls`;`block:constant_info list`;`q:source_block_pass`;`result:source_full_env`]SOURCE_BLOCK_TAIL_TABLES_RESOLVED) THEN ASM_REWRITE_TAC[]]);;
let SOURCE_FULL_BASIS_TABLES_RESOLVED = prove
 (`!fe kind out. source_fullTablesResolved fe /\ source_fullLift fe(source_checkBasis(source_flattenEnv fe)kind)=INR out ==>
   source_fullTablesResolved out`,
  REWRITE_TAC[SOURCE_FULL_LIFT_SUCCESS] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_FULL_SET_TABLES_RESOLVED THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BASIS_RESULT_GEOMETRY]);;
let SOURCE_FULL_INDUCTIVE_TABLES_RESOLVED = prove
 (`!r fe block np out. source_fullTablesResolved fe /\ source_checkFullInductive r fe block np=INR out ==>
   source_fullTablesResolved out`,
  REWRITE_TAC[SOURCE_FULL_INDUCTIVE_RUN] THEN MESON_TAC[SOURCE_FULL_BASIS_TABLES_RESOLVED;SOURCE_CHECK_BLOCK_TABLES_RESOLVED]);;
let SOURCE_FULL_DECL_TABLES_RESOLVED = prove
 (`!d r pins fe out. source_fullTablesResolved fe /\ source_checkFullDecl r pins fe d=INR out ==>
   source_fullTablesResolved out`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THENL
   [ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;
    MESON_TAC[SOURCE_FULL_INDUCTIVE_TABLES_RESOLVED];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FULL_LIFT_SUCCESS;SOURCE_BIND_SUCCESS] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_FULL_SET_TABLES_RESOLVED THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[SOURCE_AXIOM_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_DEFN_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_THM_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_OPAQUE_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_BASIS_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_QUOTIENT_RESULT_GEOMETRY]]);;
let SOURCE_FULL_FOLD_TABLES_RESOLVED = prove
 (`!ds r pins fe out. source_fullTablesResolved fe /\ source_checkFullFold r pins fe ds=INR out ==>
   source_fullTablesResolved out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;injectivity "sum"] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_SUCCESS] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `source_fullTablesResolved x` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_FULL_DECL_TABLES_RESOLVED]; ASM_MESON_TAC[]]]);;
let SOURCE_ACCEPTED_FOLD_PROJECTION_RESOLVED = prove
 (`!ds r pins out. source_checkFullFold r pins source_fullEmpty ds=INR out ==>
   source_resolutionProjections(source_flattenEnv out)(source_flattenEnv out)`,
  MESON_TAC[SOURCE_FULL_FOLD_TABLES_RESOLVED;SOURCE_FULL_EMPTY_TABLES_RESOLVED;SOURCE_FULL_PROJECTION_RESOLVED]);;
let source_resolution_table_fold_theorems=[
 "SOURCE_BLOCK_PASS_TABLES_RESOLVED",SOURCE_BLOCK_PASS_TABLES_RESOLVED;
 "SOURCE_BLOCK_TAIL_TABLES_RESOLVED",SOURCE_BLOCK_TAIL_TABLES_RESOLVED;
 "SOURCE_CHECK_BLOCK_TABLES_RESOLVED",SOURCE_CHECK_BLOCK_TABLES_RESOLVED;
 "SOURCE_FULL_BASIS_TABLES_RESOLVED",SOURCE_FULL_BASIS_TABLES_RESOLVED;
 "SOURCE_FULL_INDUCTIVE_TABLES_RESOLVED",SOURCE_FULL_INDUCTIVE_TABLES_RESOLVED;
 "SOURCE_FULL_DECL_TABLES_RESOLVED",SOURCE_FULL_DECL_TABLES_RESOLVED;
 "SOURCE_FULL_FOLD_TABLES_RESOLVED",SOURCE_FULL_FOLD_TABLES_RESOLVED;
 "SOURCE_ACCEPTED_FOLD_PROJECTION_RESOLVED",SOURCE_ACCEPTED_FOLD_PROJECTION_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION TABLE FOLD VERIFIED] %s\n%!" name)source_resolution_table_fold_theorems;;
