(* The literal table fold leaves constants unchanged and keeps every
   earlier projection available.  These are effects of the executed
   source operations, independent of the new entries' typing proofs. *)
open Con_leche;;
open Source_syntax;;
open Source_lambda;;
open Source_block_table_invariant;;
open Source_projection_install;;
open Source_table_records;;
open Source_table_flatten;;
open Source_table_field_laws;;
open Source_table_graded_transfer;;
open Source_resolution_reading;;
let SOURCE_TABLE_STEP_GROWTH = prove
 (`!ctors sortss p ms fe out. source_tableStep p ms ctors sortss fe=INR out ==>
   env_consts(source_flattenEnv out)=env_consts(source_flattenEnv fe) /\
   (!sn i. (?entry. Env_findProj(source_flattenEnv fe)sn i=SOME entry) ==>
      ?entry. Env_findProj(source_flattenEnv out)sn i=SOME entry)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`ctors:(constant_val#num)list`;`sortss:(klevel list)list`;`p:source_block_shape`;
    `ms:source_member_shape`;`fe:source_full_env`;`out:source_full_env`]SOURCE_TABLE_STEP_EFFECT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num`(X_CHOOSE_THEN `sorts:klevel list` ASSUME_TAC)))) THENL
   [REWRITE_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_checkStructProjTable(cv_name(source_ms_cvT ms))(cv_name cv)(source_blockLps p)(source_bs_nP p)nf(source_bs_resSort p)
     (source_structProjGuards(cv_type cv)(source_bs_nP p)nf sorts)cv fe=INR out` THEN
  REWRITE_TAC[SOURCE_STRUCT_PROJ_TABLE_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `bodies:kexpr list` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_FLATTEN_ENV;SOURCE_FULL_ADD_TABLE;SOURCE_FULL_CONSTS;env_consts];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FULL_ADD_TABLE_FIELD_LOOKUP] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;
let SOURCE_BLOCK_TABLES_GROWTH = prove
 (`!entries p fe out. source_checkBlockTables p entries fe=INR out ==>
   env_consts(source_flattenEnv out)=env_consts(source_flattenEnv fe) /\
   (!sn i. (?entry. Env_findProj(source_flattenEnv fe)sn i=SOME entry) ==>
      ?entry. Env_findProj(source_flattenEnv out)sn i=SOME entry)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_TABLES;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  SPEC_TAC(`h:source_member_shape#(constant_val#num)list#(klevel list)list`,
    `h:source_member_shape#(constant_val#num)list#(klevel list)list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_BLOCK_TABLES_STEP;SOURCE_BIND_SUCCESS] THEN
  ASM_MESON_TAC[SOURCE_TABLE_STEP_GROWTH]);;
let SOURCE_BLOCK_TABLES_RETAINED = prove
 (`!entries S cval p fe out. source_checkBlockTables p entries fe=INR out ==>
   source_retainedNames cval(source_flattenEnv fe)cval(source_flattenEnv out) /\
   GradedTransfer S cval(source_flattenEnv fe)cval(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`entries:(source_member_shape#(constant_val#num)list#(klevel list)list)list`;
    `p:source_block_shape`;`fe:source_full_env`;`out:source_full_env`]SOURCE_BLOCK_TABLES_GROWTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_RETAINED_NAMES] THEN ASM_SIMP_TAC[SOURCE_TABLE_FIND_SAME_CONSTANTS];
    MATCH_MP_TAC SOURCE_GRADED_TRANSFER_TABLE_GROWTH THEN ASM_REWRITE_TAC[]]);;
let source_projection_table_growth_theorems=[
 "SOURCE_TABLE_STEP_GROWTH",SOURCE_TABLE_STEP_GROWTH;
 "SOURCE_BLOCK_TABLES_GROWTH",SOURCE_BLOCK_TABLES_GROWTH;
 "SOURCE_BLOCK_TABLES_RETAINED",SOURCE_BLOCK_TABLES_RETAINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION TABLE GROWTH VERIFIED] %s\n%!" name)source_projection_table_growth_theorems;;
