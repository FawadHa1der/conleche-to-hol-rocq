(* Source-only same-statement history consumer of the literal accepted
   table-fold model proof. All original sources are unchanged. Explicit
   subgoals avoid depending on the number/order of simplifier residuals.
   Uncompiled/unsealed; no full-history assumption at intermediate table states. *)
(* Assemble the history state after the literal table fold.  The two new
   semantic projection obligations remain explicit here and are discharged
   by the accepted-pass typing and field-law compositions.  Name/scope
   evidence comes from the existing successful source fold. *)
open Con_leche;;
open Source_projection_table_growth;;
open Source_projection_table_model_runs_exact;;
open Source_projection_table_static;;
open Source_projection_table_history_records;;
open Source_container_history_state;;
open Source_container_history_installed_state;;
open Source_structure_invariant;;
let SOURCE_BLOCK_TABLES_HISTORY_MODELS_EXACT = prove
 (`!entries S cval p fe out.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv fe) /\
   source_checkBlockTables p entries fe=INR out /\
   source_projectionNames(source_flattenEnv out) /\ source_projectionScoped(source_flattenEnv out) /\
   source_projectionTypes S cval(source_flattenEnv out) /\
   source_projectionFields S cval(source_flattenEnv out) ==>
   source_containerHistoryState S cval(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`entries:(source_member_shape#(constant_val#num)list#(klevel list)list)list`;
    `p:source_block_shape`;`fe:source_full_env`;`out:source_full_env`]SOURCE_BLOCK_TABLES_GROWTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_containerHistoryState S cval(source_flattenEnv fe)` THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_STATE] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv fe`;`source_flattenEnv out`]
    SOURCE_TABLE_STATIC_VALUES) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv fe`;`source_flattenEnv out`]
    SOURCE_TABLE_CERTIFICATES) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  SUBGOAL_THEN `GradedEnvModel S (source_flattenEnv out) cval` ASSUME_TAC THENL
   [MP_TAC(SPECL[`entries:(source_member_shape#(constant_val#num)list#(klevel list)list)list`;
      `S:st_ops`;`cval:kname->(kname->num)->V`;`p:source_block_shape`;
      `fe:source_full_env`;`out:source_full_env`]SOURCE_BLOCK_TABLES_MODEL_EXACT) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `source_structureLaws S cval(source_flattenEnv out)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_STRUCTURE_LAWS] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_STRUCTURE_LAWS];ALL_TAC] THEN
  SUBGOAL_THEN `source_runtimeIotaShape(source_flattenEnv out)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_RUNTIME_IOTA_SAME_CONSTANTS];ALL_TAC] THEN
  SUBGOAL_THEN `source_containerRecursorHistoryState S cval(source_flattenEnv out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CONTAINER_RECURSOR_HISTORY_TABLE_GROWTH THEN
    EXISTS_TAC `source_flattenEnv fe` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_STATE] THEN ASM_REWRITE_TAC[]);;
let SOURCE_BLOCK_TABLES_HISTORY_INSTALLED_MODELS_EXACT = prove
 (`!entries S cval p fe out blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_checkBlockTables p entries fe=INR out /\
   source_projectionNames(source_flattenEnv out) /\ source_projectionScoped(source_flattenEnv out) /\
   source_projectionTypes S cval(source_flattenEnv out) /\
   source_projectionFields S cval(source_flattenEnv out) ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)cval blocks`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_containerHistoryState S cval(source_flattenEnv out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_TABLES_HISTORY_MODELS_EXACT THEN
    MAP_EVERY EXISTS_TAC[`entries:(source_member_shape#(constant_val#num)list#(klevel list)list)list`;
      `p:source_block_shape`;`fe:source_full_env`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`entries:(source_member_shape#(constant_val#num)list#(klevel list)list)list`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`p:source_block_shape`;`fe:source_full_env`;`out:source_full_env`;
    `blocks:source_lfp_datum list`]SOURCE_BLOCK_TABLES_HISTORY_RECORDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE];MESON_TAC[]]);;
let source_projection_table_history_models_exact_theorems=[
 "SOURCE_BLOCK_TABLES_HISTORY_MODELS_EXACT",SOURCE_BLOCK_TABLES_HISTORY_MODELS_EXACT;
 "SOURCE_BLOCK_TABLES_HISTORY_INSTALLED_MODELS_EXACT",SOURCE_BLOCK_TABLES_HISTORY_INSTALLED_MODELS_EXACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION TABLE HISTORY MODELS EXACT VERIFIED] %s\n%!" name)source_projection_table_history_models_exact_theorems;;
