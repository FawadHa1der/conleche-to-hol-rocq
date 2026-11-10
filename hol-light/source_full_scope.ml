(* Projection scope follows the actual unrestricted declaration dispatcher and
   fold, including generated recursors and newly installed structure tables. *)
open Con_leche;;
open Source_inference;;
open Source_table_records;;
open Source_block_pass_records;;
open Source_block_pass;;
open Source_block_tail;;
open Source_full_dispatch;;
open Source_table_scope;;
let SOURCE_BLOCK_PASS_SCOPED = prove
 (`!r fe p isRec q. source_fullTablesScoped fe /\ source_checkBlockPass r fe p isRec=INR q ==>
   source_fullTablesScoped(source_passEnv q)`,
  REWRITE_TAC[SOURCE_FULL_TABLES_SCOPED] THEN MESON_TAC[SOURCE_BLOCK_PASS_TABLES]);;
let SOURCE_BLOCK_TAIL_SCOPED = prove
 (`!r block q result. source_fullTablesScoped(source_passEnv q) /\ source_checkBlockTail r block q=INR result ==>
   source_fullTablesScoped result`,
  REWRITE_TAC[SOURCE_BLOCK_TAIL_RUN;LET_DEF;LET_END_DEF] THEN
  MESON_TAC[SOURCE_BLOCK_TABLES_SCOPED;SOURCE_FULL_CONSTS_TABLES_SCOPED]);;
let SOURCE_CHECK_BLOCK_SCOPED = prove
 (`!r fe block p result. source_fullTablesScoped fe /\ source_checkBlock r fe block p=INR result ==>
   source_fullTablesScoped result`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_RUN] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `source_fullTablesScoped(source_passEnv q)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]SOURCE_BLOCK_PASS_SCOPED) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`r:source_calls`;`block:constant_info list`;`q:source_block_pass`;`result:source_full_env`]SOURCE_BLOCK_TAIL_SCOPED) THEN ASM_REWRITE_TAC[]]);;
let SOURCE_FULL_LIFT_SCOPED = prove
 (`!fe result out. source_fullTablesScoped fe /\ source_fullLift fe result=INR out ==>
   source_fullTablesScoped out`,
  REWRITE_TAC[SOURCE_FULL_LIFT_SUCCESS] THEN MESON_TAC[SOURCE_FULL_CONSTS_TABLES_SCOPED]);;
let SOURCE_FULL_INDUCTIVE_SCOPED = prove
 (`!r fe block np out. source_fullTablesScoped fe /\ source_checkFullInductive r fe block np=INR out ==>
   source_fullTablesScoped out`,
  REWRITE_TAC[SOURCE_FULL_INDUCTIVE_RUN] THEN MESON_TAC[SOURCE_FULL_LIFT_SCOPED;SOURCE_CHECK_BLOCK_SCOPED]);;
let SOURCE_FULL_DECL_SCOPED = prove
 (`!d r pins fe out. source_fullTablesScoped fe /\ source_checkFullDecl r pins fe d=INR out ==>
   source_fullTablesScoped out`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN MESON_TAC[SOURCE_FULL_LIFT_SCOPED;SOURCE_FULL_INDUCTIVE_SCOPED]);;
let SOURCE_FULL_FOLD_SCOPED = prove
 (`!ds r pins fe out. source_fullTablesScoped fe /\ source_checkFullFold r pins fe ds=INR out ==>
   source_fullTablesScoped out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;injectivity "sum"] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_SUCCESS] THEN ASM_MESON_TAC[SOURCE_FULL_DECL_SCOPED]]);;
let SOURCE_FULL_FOLD_PROJECTION_SCOPE = prove
 (`!ds r pins out. source_checkFullFold r pins source_fullEmpty ds=INR out ==>
   source_projectionScoped(source_flattenEnv out)`,
  MESON_TAC[SOURCE_FULL_FOLD_SCOPED;SOURCE_FULL_EMPTY_TABLES_SCOPED;SOURCE_FULL_PROJECTION_SCOPED]);;
let source_full_scope_theorems = [
 "SOURCE_BLOCK_PASS_SCOPED",SOURCE_BLOCK_PASS_SCOPED;
 "SOURCE_BLOCK_TAIL_SCOPED",SOURCE_BLOCK_TAIL_SCOPED;
 "SOURCE_CHECK_BLOCK_SCOPED",SOURCE_CHECK_BLOCK_SCOPED;
 "SOURCE_FULL_LIFT_SCOPED",SOURCE_FULL_LIFT_SCOPED;
 "SOURCE_FULL_INDUCTIVE_SCOPED",SOURCE_FULL_INDUCTIVE_SCOPED;
 "SOURCE_FULL_DECL_SCOPED",SOURCE_FULL_DECL_SCOPED;
 "SOURCE_FULL_FOLD_SCOPED",SOURCE_FULL_FOLD_SCOPED;
 "SOURCE_FULL_FOLD_PROJECTION_SCOPE",SOURCE_FULL_FOLD_PROJECTION_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FULL SCOPE VERIFIED] %s\n%!" name)source_full_scope_theorems;;
