(* Raw iota scopes survive the exact unrestricted general-block pass and
   tail. Table installation changes projections but retains all constants. *)
open Con_leche;;
open Source_rule_rhs_install;;
open Source_rule_scope_install;;
open Source_block_pass;;
open Source_block_tail;;
open Source_block_table_invariant;;
let SOURCE_IOTA_SCOPED = new_definition
 `source_iotaScoped env <=> source_rulesScoped env /\ source_ruleRhsScoped env`;;
let SOURCE_IOTA_SCOPE_CONSTS = prove
 (`!env out. env_consts out=env_consts env ==> (source_iotaScoped out <=> source_iotaScoped env)`,
  REWRITE_TAC[SOURCE_IOTA_SCOPED;SOURCE_RULES_SCOPED;SOURCE_RULE_RHS_SCOPED;ENV_FIND] THEN MESON_TAC[]);;
let SOURCE_IOTA_SCOPE_EMPTY = prove
 (`source_iotaScoped Env_empty`,
  REWRITE_TAC[SOURCE_IOTA_SCOPED;SOURCE_RULES_SCOPE_EMPTY;SOURCE_RULE_RHS_EMPTY]);;
let SOURCE_IOTA_SCOPE_NONREC = prove
 (`!env ci. source_iotaScoped env /\ (!cv mI rP rules. ~(ci=CIRec cv mI rP rules)) ==>
   source_iotaScoped(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IOTA_SCOPED] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RULES_SCOPE_CONS;MATCH_MP_TAC SOURCE_RULE_RHS_CONS] THEN ASM_MESON_TAC[]);;
let SOURCE_INDS_IOTA_SCOPE = prove
 (`!cvs p isRec i env. source_iotaScoped env ==> source_iotaScoped(source_consBlockInds p isRec cvs i env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_INDS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_IOTA_SCOPE_NONREC THEN ASM_REWRITE_TAC[distinctness "constant_info"]);;
let SOURCE_SUM_CTORS_IOTA_SCOPE = prove
 (`!cs np env. source_iotaScoped env ==> source_iotaScoped(source_consSumCtors np cs env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_SUM_CTORS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_IOTA_SCOPE_NONREC THEN ASM_REWRITE_TAC[distinctness "constant_info"]);;
let SOURCE_BLOCK_CTORS_IOTA_SCOPE = prove
 (`!css np env. source_iotaScoped env ==> source_iotaScoped(source_consBlockCtors np css env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_CTORS] THEN ASM_MESON_TAC[SOURCE_SUM_CTORS_IOTA_SCOPE]);;
let SOURCE_BLOCK_INDS_IOTA_SCOPE = prove
 (`!r env p isRec out cvs p1. source_iotaScoped env /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==>
   source_iotaScoped out`,
  REWRITE_TAC[SOURCE_BLOCK_INDS_RUN] THEN MESON_TAC[SOURCE_INDS_IOTA_SCOPE]);;
let SOURCE_BLOCK_PASS_IOTA_SCOPE = prove
 (`!r fe p isRec q. source_iotaScoped(source_flattenEnv fe) /\ source_checkBlockPass r fe p isRec=INR q ==>
   source_iotaScoped(source_flattenEnv(source_passEnv q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?env1. source_checkBlockInds r(source_flattenEnv fe)p isRec=INR(env1,source_passFormers q,source_passShape q) /\
   source_fullConsts(source_passEnv q)=env_consts env1`(X_CHOOSE_THEN `env1:kenv` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_PASS_FORMERS];ALL_TAC] THEN
  SUBGOAL_THEN `env_consts(source_flattenEnv(source_passEnv q))=env_consts env1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_FLATTEN_ENV;env_consts];ASM_MESON_TAC[SOURCE_IOTA_SCOPE_CONSTS;SOURCE_BLOCK_INDS_IOTA_SCOPE]]);;
let SOURCE_BLOCK_PASS_CLASS_SCOPE = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   ALL(source_majorParamScope(source_bs_nP(source_passShape q)))(source_passClasses q)`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_PASS;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[SOURCE_PASS_SHAPE;SOURCE_PASS_CLASSES] THEN ASM_MESON_TAC[SOURCE_BLOCK_CLASSES_SCOPE;PAIR]);;
let SOURCE_BLOCK_TABLES_CONSTANTS = prove
 (`!entries p fe out. source_checkBlockTables p entries fe=INR out ==> source_fullConsts out=source_fullConsts fe`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_TABLES;injectivity "sum"] THEN MESON_TAC[];
    SPEC_TAC(`h:source_member_shape#(constant_val#num)list#(klevel list)list`,`h:source_member_shape#(constant_val#num)list#(klevel list)list`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_BLOCK_TABLES_STEP;SOURCE_BIND_SUCCESS] THEN
    ASM_MESON_TAC[SOURCE_TABLE_STEP_EFFECT;SOURCE_STRUCT_PROJ_TABLE_CONSTANTS]]);;
let SOURCE_BLOCK_TABLES_IOTA_SCOPE = prove
 (`!entries p fe out. source_iotaScoped(source_flattenEnv fe) /\ source_checkBlockTables p entries fe=INR out ==>
   source_iotaScoped(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `env_consts(source_flattenEnv out)=env_consts(source_flattenEnv fe)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_FLATTEN_ENV;env_consts] THEN ASM_MESON_TAC[SOURCE_BLOCK_TABLES_CONSTANTS];
    ASM_MESON_TAC[SOURCE_IOTA_SCOPE_CONSTS]]);;
let SOURCE_GEN_REC_IOTA_SCOPE = prove
 (`!r env p nested params tbl rd ms cvs block out find base.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out /\
   ALL(source_majorParamScope(source_bs_nP p))ms /\ source_iotaScoped base ==>
   source_iotaScoped(source_consBlockRecsT find p 0 out base)`,
  REWRITE_TAC[SOURCE_IOTA_SCOPED] THEN MESON_TAC[SOURCE_GEN_REC_RULES_SCOPE;SOURCE_GEN_REC_INSTALLED_RHS_SCOPE]);;
let source_block_iota_scopes_theorems=[
 "SOURCE_IOTA_SCOPE_CONSTS",SOURCE_IOTA_SCOPE_CONSTS;
 "SOURCE_IOTA_SCOPE_EMPTY",SOURCE_IOTA_SCOPE_EMPTY;
 "SOURCE_IOTA_SCOPE_NONREC",SOURCE_IOTA_SCOPE_NONREC;
 "SOURCE_INDS_IOTA_SCOPE",SOURCE_INDS_IOTA_SCOPE;
 "SOURCE_SUM_CTORS_IOTA_SCOPE",SOURCE_SUM_CTORS_IOTA_SCOPE;
 "SOURCE_BLOCK_CTORS_IOTA_SCOPE",SOURCE_BLOCK_CTORS_IOTA_SCOPE;
 "SOURCE_BLOCK_INDS_IOTA_SCOPE",SOURCE_BLOCK_INDS_IOTA_SCOPE;
 "SOURCE_BLOCK_PASS_IOTA_SCOPE",SOURCE_BLOCK_PASS_IOTA_SCOPE;
 "SOURCE_BLOCK_PASS_CLASS_SCOPE",SOURCE_BLOCK_PASS_CLASS_SCOPE;
 "SOURCE_BLOCK_TABLES_CONSTANTS",SOURCE_BLOCK_TABLES_CONSTANTS;
 "SOURCE_BLOCK_TABLES_IOTA_SCOPE",SOURCE_BLOCK_TABLES_IOTA_SCOPE;
 "SOURCE_GEN_REC_IOTA_SCOPE",SOURCE_GEN_REC_IOTA_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK IOTA SCOPES VERIFIED] %s\n%!" name)source_block_iota_scopes_theorems;;
