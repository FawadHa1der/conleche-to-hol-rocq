(* The actual temporary empty-rule recursor entry preserves runtime metadata.
   Its prefix bound is the one checked in the generated recursor type loop. *)
open Con_leche;;
open Source_block_metadata;;
open Source_runtime_iota_shape;;
open Source_rule_scope_install;;
open Source_rule_rhs_install;;
open Source_k_capability_state;;
open Source_sort_capability_state;;
open Source_resolution_eta_guards;;
open Source_nat_growth;;
open Source_rec_value_model;;
let SOURCE_BARE_HEAD_RUNTIME_IOTA_SHAPE = prove
 (`!env cv mi rp. source_runtimeIotaShape env /\ Env_find env(cv_name cv)=NONE /\ rp<=mi+1 ==>
   source_runtimeIotaShape(MK_env(CONS(CIRec cv mi rp [])(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RUNTIME_IOTA_SHAPE] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RULES_SCOPE_CONS THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;REPEAT GEN_TAC THEN REWRITE_TAC[injectivity "constant_info"] THEN
      DISCH_THEN(fun th->MAP_EVERY(SUBST_ALL_TAC o SYM)(CONJUNCTS th)) THEN ASM_REWRITE_TAC[MEM]];
    MATCH_MP_TAC SOURCE_RULE_RHS_CONS THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;REPEAT GEN_TAC THEN REWRITE_TAC[injectivity "constant_info"] THEN
      DISCH_THEN(fun th->MAP_EVERY(SUBST_ALL_TAC o SYM)(CONJUNCTS th)) THEN ASM_REWRITE_TAC[ALL]];
    MATCH_MP_TAC SOURCE_K_SHAPE_CONS THEN ASM_REWRITE_TAC[SOURCE_CONSTANT_K_OTHER];
    MATCH_MP_TAC SOURCE_SORT_GUARD_CONS THEN ASM_REWRITE_TAC[SOURCE_CONSTANT_SORT_OTHER];
    MATCH_MP_TAC SOURCE_STORED_ETA_GROW THEN EXISTS_TAC `env:kenv` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_FRESH THEN ASM_REWRITE_TAC[ci_name;toConstantVal];
      MATCH_MP_TAC SOURCE_STORED_ETA_CONS THEN ASM_REWRITE_TAC[SOURCE_INFO_REC_ETA;ALL]]]);;
let SOURCE_BARE_FOLD_RUNTIME_IOTA_SHAPE = prove
 (`!rows p i env. source_runtimeIotaShape env /\ source_formersFresh env(MAP FST rows) /\
   (!j. j<LENGTH rows ==> source_rulePrefixAt p(i+j)<=source_majorIdxAt p(i+j)+1) ==>
   source_runtimeIotaShape(source_consBlockRecsBare p i rows env)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_BARE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[MAP] THEN STRIP_TAC THEN
  ABBREV_TAC `next=MK_env(CONS(CIRec(FST(h:constant_val#num))(source_majorIdxAt p i)
    (source_rulePrefixAt p i)[])(env_consts env))(env_tables env)` THEN
  SUBGOAL_THEN `Env_find env(cv_name(FST(h:constant_val#num)))=NONE /\
    source_formersFresh next(MAP FST(t:(constant_val#num)list))` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "next" THEN MATCH_MP_TAC SOURCE_FRESH_CONSTANT_TAIL THEN
    ASM_REWRITE_TAC[toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `source_runtimeIotaShape next` ASSUME_TAC THENL
   [EXPAND_TAC "next" THEN MATCH_MP_TAC SOURCE_BARE_HEAD_RUNTIME_IOTA_SHAPE THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_ACCEPT_TAC(REWRITE_RULE[ADD_CLAUSES;LENGTH;LT_0]
      (SPEC `0`(ASSUME `!j. j<LENGTH(CONS(h:constant_val#num)t) ==>
        source_rulePrefixAt p(i+j)<=source_majorIdxAt p(i+j)+1`)));ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_BARE;ASSUME
    `MK_env(CONS(CIRec(FST(h:constant_val#num))(source_majorIdxAt p i)
      (source_rulePrefixAt p i)[])(env_consts env))(env_tables env)=next`] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  MATCH_ACCEPT_TAC(REWRITE_RULE[LENGTH;LT_SUC;ADD_CLAUSES;ASSUME `j<LENGTH(t:(constant_val#num)list)`]
   (SPEC `SUC j`(ASSUME `!j. j<LENGTH(CONS(h:constant_val#num)t) ==>
    source_rulePrefixAt p(i+j)<=source_majorIdxAt p(i+j)+1`))));;
let source_bare_runtime_iota_shape_theorems=[
 "SOURCE_BARE_HEAD_RUNTIME_IOTA_SHAPE",SOURCE_BARE_HEAD_RUNTIME_IOTA_SHAPE;
 "SOURCE_BARE_FOLD_RUNTIME_IOTA_SHAPE",SOURCE_BARE_FOLD_RUNTIME_IOTA_SHAPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BARE RUNTIME IOTA SHAPE VERIFIED] %s\n%!" name)source_bare_runtime_iota_shape_theorems;;
