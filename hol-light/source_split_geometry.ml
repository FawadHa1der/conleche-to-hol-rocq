(* Concrete list extensions of every actual declaration branch. These
   structural facts are used to recover a pending record's visible prefix;
   no model or checker-soundness predicate is an installation premise. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_declaration_checks;;
open Source_basis_stage;;
open Source_quotient_stage;;
open Source_axiom_stage;;
open Source_nat_structural;;
open Source_nat_definition_stage;;
open Source_trust_stage;;
open Source_block_metadata;;
open Source_block_formers;;
open Source_rec_store;;
open Source_block_pass;;
open Source_block_tail;;
open Source_projection_install;;
open Source_block_table_invariant;;
open Source_full_dispatch;;
open Source_table_records;;
open Source_split_install;;
let SOURCE_SPLIT_ENV_TAIL = new_definition
 `source_splitEnvTail before after <=> ?added.
   env_consts after=APPEND added(env_consts before)`;;
let SOURCE_SPLIT_ENV_TAIL_REFL = prove
 (`!env. source_splitEnvTail env env`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_ENV_TAIL] THEN EXISTS_TAC `[]:constant_info list` THEN REWRITE_TAC[APPEND]);;
let SOURCE_SPLIT_ENV_TAIL_CONS = prove
 (`!env ci. source_splitEnvTail env(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_ENV_TAIL] THEN EXISTS_TAC `[ci:constant_info]` THEN
  REWRITE_TAC[env_consts;APPEND]);;
let SOURCE_SPLIT_ENV_TAIL_TRANS = prove
 (`!a b c. source_splitEnvTail a b /\ source_splitEnvTail b c ==> source_splitEnvTail a c`,
  REWRITE_TAC[SOURCE_SPLIT_ENV_TAIL] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[APPEND_ASSOC]);;
let SOURCE_SPLIT_BASIS_TAIL = prove
 (`!ds env. source_splitEnvTail env(source_basisInstalled ds env)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_BASIS_INSTALLED;SOURCE_SPLIT_ENV_TAIL_REFL] THEN
  ASM_MESON_TAC[SOURCE_SPLIT_ENV_TAIL_CONS;SOURCE_SPLIT_ENV_TAIL_TRANS;n_add]);;
let SOURCE_SPLIT_INDS_TAIL = prove
 (`!cvs p isRec i env. source_splitEnvTail env(source_consBlockInds p isRec cvs i env)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_INDS;SOURCE_SPLIT_ENV_TAIL_REFL] THEN
  ASM_MESON_TAC[SOURCE_SPLIT_ENV_TAIL_CONS;SOURCE_SPLIT_ENV_TAIL_TRANS]);;
let SOURCE_SPLIT_SUM_CTORS_TAIL = prove
 (`!cs np env. source_splitEnvTail env(source_consSumCtors np cs env)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CONS_SUM_CTORS;SOURCE_SPLIT_ENV_TAIL_REFL] THEN
  ASM_MESON_TAC[SOURCE_SPLIT_ENV_TAIL_CONS;SOURCE_SPLIT_ENV_TAIL_TRANS]);;
let SOURCE_SPLIT_BLOCK_CTORS_TAIL = prove
 (`!cs np env. source_splitEnvTail env(source_consBlockCtors np cs env)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_CTORS;SOURCE_SPLIT_ENV_TAIL_REFL] THEN
  ASM_MESON_TAC[SOURCE_SPLIT_SUM_CTORS_TAIL;SOURCE_SPLIT_ENV_TAIL_TRANS]);;
let SOURCE_SPLIT_RECS_TAIL = prove
 (`!rows find p i env. source_splitEnvTail env(source_consBlockRecsT find p i rows env)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T;SOURCE_SPLIT_ENV_TAIL_REFL] THEN
  ASM_MESON_TAC[SOURCE_SPLIT_ENV_TAIL_CONS;SOURCE_SPLIT_ENV_TAIL_TRANS]);;
let SOURCE_SPLIT_BASIS_RESULT_TAIL = prove
 (`!env kind out. source_checkBasis env kind=INR out ==> source_splitEnvTail env out`,
  REWRITE_TAC[SOURCE_CHECK_BASIS_RUN] THEN MESON_TAC[SOURCE_SPLIT_BASIS_TAIL]);;
let SOURCE_SPLIT_QUOTIENT_RESULT_TAIL = prove
 (`!env kind cv out. source_checkQuotient env kind cv=INR out ==> source_splitEnvTail env out`,
  REWRITE_TAC[SOURCE_CHECK_QUOTIENT_RUN] THEN
  MESON_TAC[SOURCE_SPLIT_BASIS_RESULT_TAIL;SOURCE_SPLIT_ENV_TAIL_REFL]);;
let SOURCE_SPLIT_AXIOM_RESULT_TAIL = prove
 (`!r env cv out. source_checkAxiomStage r env cv=INR out ==> source_splitEnvTail env out`,
  REWRITE_TAC[SOURCE_CHECK_AXIOM_STAGE_RUN;SOURCE_CHECK_AXIOM_AFTER_RUN;SOURCE_CHECK_QUOTIENT_SOUND_RUN] THEN
  MESON_TAC[SOURCE_SPLIT_ENV_TAIL_REFL;SOURCE_SPLIT_ENV_TAIL_CONS]);;
let SOURCE_SPLIT_DEFN_RESULT_TAIL = prove
 (`!r pins env cv value hint out. source_checkDefnNative r pins env cv value hint=INR out ==> source_splitEnvTail env out`,
  REWRITE_TAC[SOURCE_DEFN_NATIVE_RUN;SOURCE_DEFN_STRUCTURAL_RUN;SOURCE_CHECK_DEFN_RUN] THEN
  MESON_TAC[SOURCE_SPLIT_ENV_TAIL_CONS]);;
let SOURCE_SPLIT_THM_RESULT_TAIL = prove
 (`!r env cv value out. source_checkThmVal r env cv value=INR out ==> source_splitEnvTail env out`,
  REWRITE_TAC[SOURCE_CHECK_THEOREM_RUN] THEN MESON_TAC[SOURCE_SPLIT_ENV_TAIL_CONS]);;
let SOURCE_SPLIT_OPAQUE_RESULT_TAIL = prove
 (`!r env cv value out. source_checkOpaqueStage r env cv value=INR out ==> source_splitEnvTail env out`,
  REWRITE_TAC[SOURCE_CHECK_OPAQUE_STAGE_RUN;SOURCE_CHECK_OPAQUE_RUN] THEN MESON_TAC[SOURCE_SPLIT_ENV_TAIL_CONS]);;
let SOURCE_SPLIT_FULL_TAIL = new_definition
 `source_splitFullTail before after <=> ?added tables.
   source_fullConsts after=APPEND added(source_fullConsts before) /\
   source_fullTables after=APPEND tables(source_fullTables before)`;;
let SOURCE_SPLIT_FULL_TAIL_REFL = prove
 (`!fe. source_splitFullTail fe fe`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_FULL_TAIL] THEN
  MAP_EVERY EXISTS_TAC[`[]:constant_info list`;`[]:source_proj_table list`] THEN REWRITE_TAC[APPEND]);;
let SOURCE_SPLIT_FULL_TAIL_TRANS = prove
 (`!a b c. source_splitFullTail a b /\ source_splitFullTail b c ==> source_splitFullTail a c`,
  REWRITE_TAC[SOURCE_SPLIT_FULL_TAIL] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[APPEND_ASSOC]);;
let SOURCE_SPLIT_FULL_CONST_TAIL = prove
 (`!fe env. source_splitEnvTail(source_flattenEnv fe)env ==>
   source_splitFullTail fe(source_fullSetConsts(env_consts env)fe)`,
  REWRITE_TAC[SOURCE_SPLIT_ENV_TAIL;SOURCE_SPLIT_FULL_TAIL;SOURCE_FLATTEN_ENV;
    SOURCE_FULL_SET_CONSTS;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES;env_consts] THEN
  MESON_TAC[APPEND]);;
let SOURCE_SPLIT_FULL_ADD_CONST_TAIL = prove
 (`!fe ci. source_splitFullTail fe(source_fullAddConst ci fe)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_FULL_TAIL;SOURCE_FULL_ADD_CONST;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES] THEN
  MAP_EVERY EXISTS_TAC[`[ci:constant_info]`;`[]:source_proj_table list`] THEN REWRITE_TAC[APPEND]);;
let SOURCE_SPLIT_FULL_ADD_TABLE_TAIL = prove
 (`!fe tbl. source_splitFullTail fe(source_fullAddTable tbl fe)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_FULL_TAIL;SOURCE_FULL_ADD_TABLE;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES] THEN
  MAP_EVERY EXISTS_TAC[`[]:constant_info list`;`[tbl:source_proj_table]`] THEN REWRITE_TAC[APPEND]);;
let SOURCE_SPLIT_FULL_LIFT_TAIL = prove
 (`!fe result out. source_fullLift fe result=INR out /\
   (!env. result=INR env ==> source_splitEnvTail(source_flattenEnv fe)env) ==>
   source_splitFullTail fe out`,
  REWRITE_TAC[SOURCE_FULL_LIFT_SUCCESS] THEN MESON_TAC[SOURCE_SPLIT_FULL_CONST_TAIL]);;
let SOURCE_SPLIT_TABLE_STEP_TAIL = prove
 (`!ctors sorts p ms fe out. source_tableStep p ms ctors sorts fe=INR out ==>
   source_splitFullTail fe out`,
  MESON_TAC[SOURCE_TABLE_STEP_EFFECT;SOURCE_STRUCT_PROJ_TABLE_RUN;
    SOURCE_SPLIT_FULL_TAIL_REFL;SOURCE_SPLIT_FULL_ADD_TABLE_TAIL]);;
let SOURCE_SPLIT_TABLES_TAIL = prove
 (`!entries p fe out. source_checkBlockTables p entries fe=INR out ==> source_splitFullTail fe out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_TABLES;injectivity "sum"] THEN MESON_TAC[SOURCE_SPLIT_FULL_TAIL_REFL];ALL_TAC] THEN
  SPEC_TAC(`h:source_member_shape#(constant_val#num)list#(klevel list)list`,
    `h:source_member_shape#(constant_val#num)list#(klevel list)list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_BLOCK_TABLES_STEP;SOURCE_BIND_SUCCESS] THEN
  ASM_MESON_TAC[SOURCE_SPLIT_TABLE_STEP_TAIL;SOURCE_SPLIT_FULL_TAIL_TRANS]);;
let SOURCE_SPLIT_BLOCK_PASS_TAIL = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   source_splitFullTail fe(source_passEnv q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_FORMERS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `env1:kenv` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_splitEnvTail(source_flattenEnv fe)env1` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_SPLIT_INDS_TAIL];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_SPLIT_FULL_TAIL] THEN
  ASM_MESON_TAC[SOURCE_SPLIT_ENV_TAIL;SOURCE_FLATTEN_ENV;env_consts;SOURCE_BLOCK_PASS_TABLES;APPEND]);;
let SOURCE_SPLIT_BLOCK_TAIL_TAIL = prove
 (`!r block q out. source_checkBlockTail r block q=INR out ==>
   source_splitFullTail(source_passEnv q)out`,
  REWRITE_TAC[SOURCE_BLOCK_TAIL_RUN;LET_DEF;LET_END_DEF] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_SPLIT_BLOCK_CTORS_TAIL;SOURCE_SPLIT_RECS_TAIL;SOURCE_SPLIT_ENV_TAIL_TRANS;
    SOURCE_SPLIT_FULL_CONST_TAIL;SOURCE_SPLIT_TABLES_TAIL;SOURCE_SPLIT_FULL_TAIL_TRANS]);;
let SOURCE_SPLIT_BLOCK_RESULT_TAIL = prove
 (`!r fe block p out. source_checkBlock r fe block p=INR out ==> source_splitFullTail fe out`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_RUN] THEN MESON_TAC[SOURCE_SPLIT_BLOCK_PASS_TAIL;
    SOURCE_SPLIT_BLOCK_TAIL_TAIL;SOURCE_SPLIT_FULL_TAIL_TRANS]);;
let SOURCE_SPLIT_INDUCTIVE_RESULT_TAIL = prove
 (`!r fe block np out. source_checkFullInductive r fe block np=INR out ==> source_splitFullTail fe out`,
  REWRITE_TAC[SOURCE_FULL_INDUCTIVE_RUN] THEN
  MESON_TAC[SOURCE_SPLIT_FULL_LIFT_TAIL;SOURCE_SPLIT_BASIS_RESULT_TAIL;SOURCE_SPLIT_BLOCK_RESULT_TAIL]);;
let SOURCE_SPLIT_DECL_RESULT_TAIL = prove
 (`!decl r pins fe out. source_checkFullDecl r pins fe decl=INR out ==> source_splitFullTail fe out`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THENL
   [MESON_TAC[SOURCE_SPLIT_FULL_LIFT_TAIL;SOURCE_SPLIT_AXIOM_RESULT_TAIL];
    MESON_TAC[SOURCE_SPLIT_FULL_LIFT_TAIL;SOURCE_SPLIT_DEFN_RESULT_TAIL];
    REWRITE_TAC[SOURCE_FULL_LIFT_SUCCESS;SOURCE_BIND_SUCCESS] THEN
      MESON_TAC[SOURCE_SPLIT_THM_RESULT_TAIL;SOURCE_SPLIT_FULL_CONST_TAIL];
    MESON_TAC[SOURCE_SPLIT_FULL_LIFT_TAIL;SOURCE_SPLIT_OPAQUE_RESULT_TAIL];
    MESON_TAC[SOURCE_SPLIT_FULL_LIFT_TAIL;SOURCE_SPLIT_BASIS_RESULT_TAIL];
    MESON_TAC[SOURCE_SPLIT_INDUCTIVE_RESULT_TAIL];
    MESON_TAC[SOURCE_SPLIT_FULL_LIFT_TAIL;SOURCE_SPLIT_QUOTIENT_RESULT_TAIL]]);;
let SOURCE_SPLIT_INSTALL_RESULT_TAIL = prove
 (`!decl r pins i fe pend out pend'.
   source_splitInstallStep r pins i fe pend decl=INR(out,pend') ==> source_splitFullTail fe out`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_STEP] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  MESON_TAC[SOURCE_SPLIT_DECL_RESULT_TAIL;SOURCE_SPLIT_FULL_ADD_CONST_TAIL]);;
let source_split_geometry_theorems=[
 "SOURCE_SPLIT_ENV_TAIL_REFL",SOURCE_SPLIT_ENV_TAIL_REFL;
 "SOURCE_SPLIT_ENV_TAIL_CONS",SOURCE_SPLIT_ENV_TAIL_CONS;
 "SOURCE_SPLIT_ENV_TAIL_TRANS",SOURCE_SPLIT_ENV_TAIL_TRANS;
 "SOURCE_SPLIT_BASIS_TAIL",SOURCE_SPLIT_BASIS_TAIL;
 "SOURCE_SPLIT_INDS_TAIL",SOURCE_SPLIT_INDS_TAIL;
 "SOURCE_SPLIT_SUM_CTORS_TAIL",SOURCE_SPLIT_SUM_CTORS_TAIL;
 "SOURCE_SPLIT_BLOCK_CTORS_TAIL",SOURCE_SPLIT_BLOCK_CTORS_TAIL;
 "SOURCE_SPLIT_RECS_TAIL",SOURCE_SPLIT_RECS_TAIL;
 "SOURCE_SPLIT_BASIS_RESULT_TAIL",SOURCE_SPLIT_BASIS_RESULT_TAIL;
 "SOURCE_SPLIT_QUOTIENT_RESULT_TAIL",SOURCE_SPLIT_QUOTIENT_RESULT_TAIL;
 "SOURCE_SPLIT_AXIOM_RESULT_TAIL",SOURCE_SPLIT_AXIOM_RESULT_TAIL;
 "SOURCE_SPLIT_DEFN_RESULT_TAIL",SOURCE_SPLIT_DEFN_RESULT_TAIL;
 "SOURCE_SPLIT_THM_RESULT_TAIL",SOURCE_SPLIT_THM_RESULT_TAIL;
 "SOURCE_SPLIT_OPAQUE_RESULT_TAIL",SOURCE_SPLIT_OPAQUE_RESULT_TAIL;
 "SOURCE_SPLIT_FULL_TAIL_REFL",SOURCE_SPLIT_FULL_TAIL_REFL;
 "SOURCE_SPLIT_FULL_TAIL_TRANS",SOURCE_SPLIT_FULL_TAIL_TRANS;
 "SOURCE_SPLIT_FULL_CONST_TAIL",SOURCE_SPLIT_FULL_CONST_TAIL;
 "SOURCE_SPLIT_FULL_ADD_CONST_TAIL",SOURCE_SPLIT_FULL_ADD_CONST_TAIL;
 "SOURCE_SPLIT_FULL_ADD_TABLE_TAIL",SOURCE_SPLIT_FULL_ADD_TABLE_TAIL;
 "SOURCE_SPLIT_FULL_LIFT_TAIL",SOURCE_SPLIT_FULL_LIFT_TAIL;
 "SOURCE_SPLIT_TABLE_STEP_TAIL",SOURCE_SPLIT_TABLE_STEP_TAIL;
 "SOURCE_SPLIT_TABLES_TAIL",SOURCE_SPLIT_TABLES_TAIL;
 "SOURCE_SPLIT_BLOCK_PASS_TAIL",SOURCE_SPLIT_BLOCK_PASS_TAIL;
 "SOURCE_SPLIT_BLOCK_TAIL_TAIL",SOURCE_SPLIT_BLOCK_TAIL_TAIL;
 "SOURCE_SPLIT_BLOCK_RESULT_TAIL",SOURCE_SPLIT_BLOCK_RESULT_TAIL;
 "SOURCE_SPLIT_INDUCTIVE_RESULT_TAIL",SOURCE_SPLIT_INDUCTIVE_RESULT_TAIL;
 "SOURCE_SPLIT_DECL_RESULT_TAIL",SOURCE_SPLIT_DECL_RESULT_TAIL;
 "SOURCE_SPLIT_INSTALL_RESULT_TAIL",SOURCE_SPLIT_INSTALL_RESULT_TAIL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SPLIT GEOMETRY VERIFIED] %s\n%!" name)source_split_geometry_theorems;;
