(* Syntactic prefix invariants are inducted over actual mixed-fuel runs;
   neither a uniform fuel bound nor a semantic step premise is needed. *)
open Con_leche;;
open Source_full_dispatch;;
open Source_runtime_iota_shape;;
open Source_structural_knot;;
open Source_fueled_run;;
open Source_fueled_runtime;;
open Source_accepted_structural;;
open Source_full_decl_scope;;
open Source_full_scope;;
open Source_full_invariant;;
open Source_full_table_names;;
open Source_table_scope;;
open Source_table_invariant;;
open Source_table_names;;
open Source_block_iota_scopes;;
let SOURCE_FUELED_PREFIX_SHAPE = new_definition
 `source_fueledPrefixShape fe <=> source_envScoped(source_flattenEnv fe) /\
   source_fullTablesScoped fe /\ source_fullTablesWF fe /\ source_fullTableCtors fe /\
   source_runtimeIotaShape(source_flattenEnv fe)`;;
let SOURCE_FUELED_PREFIX_EMPTY = prove
 (`source_fueledPrefixShape source_fullEmpty`,
  SUBGOAL_THEN `source_runtimeIotaShape(source_flattenEnv source_fullEmpty)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_RUNTIME_IOTA_SHAPE THEN
    MAP_EVERY EXISTS_TAC[`[]:kdeclaration list`;`source_pureKnot SourceVerified 0`;`[]:nat_pin_set list`] THEN
    REWRITE_TAC[SOURCE_CHECK_FULL_FOLD];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FUELED_PREFIX_SHAPE] THEN
  ASM_MESON_TAC[SOURCE_FULL_EMPTY_DECL_SCOPE;SOURCE_FULL_EMPTY_TABLES_SCOPED;
    SOURCE_FULL_EMPTY_TABLES_WF;SOURCE_FULL_EMPTY_TABLE_CTORS]);;
let SOURCE_FUELED_PREFIX_STEP = prove
 (`!decl r pins fe out. source_fueledPrefixShape fe /\ source_checkFullDecl r pins fe decl=INR out ==>
   source_fueledPrefixShape out`,
  REWRITE_TAC[SOURCE_FUELED_PREFIX_SHAPE] THEN
  MESON_TAC[SOURCE_FULL_DECL_SYNTAX_SCOPE;SOURCE_FULL_DECL_SCOPED;SOURCE_FULL_DECL_WF;
    SOURCE_FULL_DECL_TABLE_CTORS;SOURCE_FUELED_RUNTIME_DECL]);;
let SOURCE_FUELED_RUN_SHAPE = prove
 (`!ds mode pins fe out. source_fueledPrefixShape fe /\ source_fueledRun mode pins ds fe out ==>
   source_fueledPrefixShape out`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_FUELED_RUN_NIL;SOURCE_FUELED_RUN_CONS] THEN
  ASM_MESON_TAC[SOURCE_FUELED_PREFIX_STEP]);;
let SOURCE_FUELED_ACCEPTED_SHAPE = prove
 (`!ds mode pins out. source_fueledRun mode pins ds source_fullEmpty out ==>
   source_fueledPrefixShape out`,
  MESON_TAC[SOURCE_FUELED_RUN_SHAPE;SOURCE_FUELED_PREFIX_EMPTY]);;
let SOURCE_FUELED_PREFIX_SCOPES = prove
 (`!fe. source_fueledPrefixShape fe ==>
   source_envScoped(source_flattenEnv fe) /\ source_rulesScoped(source_flattenEnv fe) /\
   source_ruleRhsScoped(source_flattenEnv fe) /\ source_projectionScoped(source_flattenEnv fe)`,
  REWRITE_TAC[SOURCE_FUELED_PREFIX_SHAPE;SOURCE_RUNTIME_IOTA_SHAPE] THEN
  MESON_TAC[SOURCE_FULL_PROJECTION_SCOPED]);;
let SOURCE_FUELED_PREFIX_STRUCTURAL = prove
 (`!fe mode fuel. source_fueledPrefixShape fe ==>
   source_callsShift(source_flattenEnv fe)(source_pureKnot mode fuel) /\
   source_callsFrames(source_flattenEnv fe)(source_pureKnot mode fuel)`,
  MESON_TAC[SOURCE_FUELED_PREFIX_SCOPES;SOURCE_STRUCTURAL_KNOT_SHIFT;SOURCE_STRUCTURAL_KNOT_FRAMES]);;
let SOURCE_FUELED_FORMERS_STRUCTURAL = prove
 (`!r base p isRec out cvs p1 mode fuel.
   source_fueledPrefixShape base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) ==>
   source_callsShift out(source_pureKnot mode fuel) /\ source_callsFrames out(source_pureKnot mode fuel)`,
  MESON_TAC[SOURCE_FUELED_PREFIX_SCOPES;SOURCE_FORMERS_STRUCTURAL_SCOPES;
    SOURCE_STRUCTURAL_KNOT_SHIFT;SOURCE_STRUCTURAL_KNOT_FRAMES]);;
let source_fueled_scopes_theorems=[
 "SOURCE_FUELED_PREFIX_EMPTY",SOURCE_FUELED_PREFIX_EMPTY;
 "SOURCE_FUELED_PREFIX_STEP",SOURCE_FUELED_PREFIX_STEP;
 "SOURCE_FUELED_RUN_SHAPE",SOURCE_FUELED_RUN_SHAPE;
 "SOURCE_FUELED_ACCEPTED_SHAPE",SOURCE_FUELED_ACCEPTED_SHAPE;
 "SOURCE_FUELED_PREFIX_SCOPES",SOURCE_FUELED_PREFIX_SCOPES;
 "SOURCE_FUELED_PREFIX_STRUCTURAL",SOURCE_FUELED_PREFIX_STRUCTURAL;
 "SOURCE_FUELED_FORMERS_STRUCTURAL",SOURCE_FUELED_FORMERS_STRUCTURAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FUELED SCOPES VERIFIED] %s\n%!" name)source_fueled_scopes_theorems;;
