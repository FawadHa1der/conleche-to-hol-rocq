(* The rule-less recursors are placed in the actual reverse-order overlay;
   the constructor index and projection tables stay shared. Its concrete
   type and prefix scopes come from the accepted generated-type loop. *)
open Con_leche;;
open Source_actual_cached_rec_types;;
open Source_actual_cached_rule_checks;;
open Source_indexed_env;;
open Source_indexed_lookup_v2;;
open Source_table_records;;
open Source_table_flatten;;
open Source_block_shape;;
open Source_block_metadata;;
open Source_block_level_lists;;
open Source_block_telescope;;
open Source_rec_stage;;
open Source_rec_typecheck;;
open Source_rec_scope;;
open Source_checked_bare_runtime_shape;;
open Source_value_scope;;
open Source_rule_scope_install;;
open Source_rule_rhs_install;;
open Source_projection_frames;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_fuel_run_composition;;
let SOURCE_BLOCK_REC_INFOS_BARE = new_recursive_definition list_RECURSION
 `(!p i.source_blockRecInfosBare [] p i=[]) /\
  (!row rows p i.source_blockRecInfosBare(CONS row rows)p i=
   CONS(CIRec(FST row)(source_majorIdxAt p i)(source_rulePrefixAt p i)[])
    (source_blockRecInfosBare rows p(SUC i)))`;;
let SOURCE_INDEXED_CLASS_FER_OVERLAY = new_definition
 `source_indexedClassFeROverlay p ms gens classes fe=source_indexedOverlayWith fe
   (REVERSE(source_blockRecInfosBare
    (MAP(\q.(FST q,source_majorNumIndices(source_getDefault ms(SND q)source_defaultMajor)))
     (source_zip gens classes))p 0))`;;
let SOURCE_BARE_INFOS_FOLD_ENV = prove
 (`!rows p i env.source_consBlockRecsBare p i rows env=
   MK_env(APPEND(REVERSE(source_blockRecInfosBare rows p i))(env_consts env))(env_tables env)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `env:kenv`(cases "kenv")) THEN
    REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_BARE;SOURCE_BLOCK_REC_INFOS_BARE;REVERSE;APPEND;env_consts;env_tables];
    ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_BARE;SOURCE_BLOCK_REC_INFOS_BARE;
     REVERSE;APPEND_ASSOC;APPEND;env_consts;env_tables]]);;
let SOURCE_INDEXED_OVERLAY_FLATTEN = prove
 (`!before added.source_flattenEnv(source_indexedEnv(source_indexedOverlayWith(source_indexedMake before)added))=
   MK_env(APPEND added(env_consts(source_flattenEnv before)))(env_tables(source_flattenEnv before))`,
  REWRITE_TAC[SOURCE_INDEXED_OVERLAY_WITH;SOURCE_INDEXED_MAKE;SOURCE_INDEXED_ENV;
   SOURCE_FLATTEN_ENV;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES;env_consts;env_tables]);;
let SOURCE_FIND_CONST_APPEND_EXACT = prove
 (`!added:constant_info list. !old name.find_const(APPEND added old)name=
   match find_const added name with SOME ci -> SOME ci | NONE -> find_const old name`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;find_const] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_INDEXED_OVERLAY_CANONICAL_FIND = prove
 (`!before added name.source_indexedFind(source_indexedOverlayWith(source_indexedMake before)added)name=
   Env_find(source_flattenEnv(source_indexedEnv(source_indexedOverlayWith(source_indexedMake before)added)))name`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INDEXED_OVERLAY_FLATTEN;ENV_FIND;env_consts;
   SOURCE_FIND_CONST_APPEND_EXACT;SOURCE_INDEXED_FIND;SOURCE_INDEXED_OVERLAY_WITH;
   SOURCE_INDEXED_MAKE;SOURCE_INDEXED_OVERLAY;SOURCE_INDEXED_MAP;SOURCE_INDEXED_VISIBLE;
   SOURCE_INDEXED_BASE;SOURCE_INDEXED_EMPTY_BASE;APPEND_NIL;
   SOURCE_FLATTEN_ENV;env_consts] THEN
  STRUCT_CASES_TAC(ISPEC `find_const(added:constant_info list)name`(cases "option")) THEN
  ASM_REWRITE_TAC[GSYM SOURCE_INDEX_READ] THEN
  MATCH_MP_TAC SOURCE_INDEX_READ_BUILD_FULL THEN REWRITE_TAC[LE_ADD]);;
let SOURCE_INDEXED_OVERLAY_CANONICAL_TABLE = prove
 (`!before added name.source_indexedFindTable(source_indexedOverlayWith(source_indexedMake before)added)name=
   source_fullFindTable(source_indexedEnv(source_indexedOverlayWith(source_indexedMake before)added))name`,
  REWRITE_TAC[SOURCE_INDEXED_FIND_TABLE;SOURCE_INDEXED_OVERLAY_CANONICAL_FIND;
   SOURCE_FLATTEN_FIND;SOURCE_FULL_FIND_TABLE] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_INDEXED_RAW_TABLE;SOURCE_INDEXED_OVERLAY_WITH;SOURCE_INDEXED_MAKE;
   SOURCE_INDEXED_TABLES;SOURCE_INDEXED_BASE;SOURCE_INDEXED_ENV;SOURCE_FULL_TABLES;
   SOURCE_INDEXED_EMPTY_BASE;SOURCE_INDEX_TABLE_BUILD_FIND] THEN
  STRUCT_CASES_TAC(ISPEC `source_find(\tbl.source_tableStruct tbl=name)(source_fullTables before)`(cases "option")) THEN
  REWRITE_TAC[]);;
let SOURCE_INDEXED_OVERLAY_CANONICAL_WF = prove
 (`!before added.source_fullTablesWF before ==>
   source_fullTablesWF(source_indexedEnv(source_indexedOverlayWith(source_indexedMake before)added))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FULL_TABLES_WF;SOURCE_INDEXED_OVERLAY_WITH;
   SOURCE_INDEXED_MAKE;SOURCE_INDEXED_ENV;SOURCE_FULL_TABLES;SOURCE_FULL_FIND;SOURCE_FULL_CONSTS;
   GSYM ALL_MEM;SOURCE_FIND_CONST_APPEND_EXACT] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `tbl:source_proj_table` THEN DISCH_TAC THEN
  STRUCT_CASES_TAC(ISPEC `find_const(added:constant_info list)(source_tableStruct tbl)`(cases "option")) THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_INDEXED_OVERLAY_CANONICAL_PROJ = prove
 (`!before added name field.source_fullTablesWF before ==>
   source_indexedFindProj(source_indexedOverlayWith(source_indexedMake before)added)name field=
   Env_findProj(source_flattenEnv(source_indexedEnv(source_indexedOverlayWith(source_indexedMake before)added)))name field`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_FULL_PROJECTION_REFINEMENT;SOURCE_INDEXED_OVERLAY_CANONICAL_WF] THEN
  REWRITE_TAC[SOURCE_INDEXED_FIND_PROJ;SOURCE_FULL_FIND_PROJ;SOURCE_INDEXED_OVERLAY_CANONICAL_TABLE]);;
let SOURCE_INDEXED_CLASS_FER_REFINEMENT = prove
 (`!before p ms gens classes.
   source_flattenEnv(source_indexedEnv(source_indexedClassFeROverlay p ms gens classes(source_indexedMake before)))=
    source_classFeR p ms gens classes(source_flattenEnv before) /\
   (!name.source_indexedFind(source_indexedClassFeROverlay p ms gens classes(source_indexedMake before))name=
    Env_find(source_classFeR p ms gens classes(source_flattenEnv before))name) /\
   (source_fullTablesWF before ==> !name field.
    source_indexedFindProj(source_indexedClassFeROverlay p ms gens classes(source_indexedMake before))name field=
     Env_findProj(source_classFeR p ms gens classes(source_flattenEnv before))name field)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `source_flattenEnv(source_indexedEnv(source_indexedClassFeROverlay p ms gens classes(source_indexedMake before)))=
    source_classFeR p ms gens classes(source_flattenEnv before)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_INDEXED_CLASS_FER_OVERLAY;SOURCE_INDEXED_OVERLAY_FLATTEN;
     SOURCE_CLASS_FER;SOURCE_BARE_INFOS_FOLD_ENV];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_INDEXED_CLASS_FER_OVERLAY;SOURCE_INDEXED_OVERLAY_CANONICAL_FIND;
   SOURCE_INDEXED_OVERLAY_CANONICAL_PROJ]);;
let SOURCE_BARE_FOLD_CORE_SCOPES = prove
 (`!rows p i env.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   ALL(\row.source_closedWithParams(cv_lparams(FST row))(cv_type(FST row)))rows /\
   (!j.j<LENGTH rows ==> source_rulePrefixAt p(i+j)<=source_majorIdxAt p(i+j)+1) ==>
   source_envScoped(source_consBlockRecsBare p i rows env) /\
   source_rulesScoped(source_consBlockRecsBare p i rows env) /\
   source_ruleRhsScoped(source_consBlockRecsBare p i rows env) /\
   source_projectionScoped(source_consBlockRecsBare p i rows env)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_BARE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_rulePrefixAt p i<=source_majorIdxAt p i+1` ASSUME_TAC THENL
   [ASM_MESON_TAC[LENGTH;LT_0;ADD_CLAUSES];ALL_TAC] THEN
  SUBGOAL_THEN `source_envScoped(MK_env(CONS(CIRec(FST h)(source_majorIdxAt p i)(source_rulePrefixAt p i)[])
    (env_consts env))(env_tables env)) /\
   source_rulesScoped(MK_env(CONS(CIRec(FST h)(source_majorIdxAt p i)(source_rulePrefixAt p i)[])
    (env_consts env))(env_tables env)) /\
   source_ruleRhsScoped(MK_env(CONS(CIRec(FST h)(source_majorIdxAt p i)(source_rulePrefixAt p i)[])
    (env_consts env))(env_tables env)) /\
   source_projectionScoped(MK_env(CONS(CIRec(FST h)(source_majorIdxAt p i)(source_rulePrefixAt p i)[])
    (env_consts env))(env_tables env))` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_SCOPE_CONS THEN ASM_REWRITE_TAC[SOURCE_CONSTANT_SCOPED;toConstantVal;const_value;distinctness "option"];
      MATCH_MP_TAC SOURCE_RULES_SCOPE_CONS THEN ASM_REWRITE_TAC[injectivity "constant_info";MEM] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC SOURCE_RULE_RHS_CONS THEN ASM_REWRITE_TAC[injectivity "constant_info";ALL];
      ASM_MESON_TAC[SOURCE_PROJECTION_SCOPED;ENV_FINDPROJ;env_tables]];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_BARE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_MESON_TAC[LENGTH;LT_SUC;ADD_CLAUSES]);;
let SOURCE_ZIP_LENGTH_LEFT_BOUND = prove
 (`!xs:A list. !ys:B list.LENGTH(source_zip xs ys)<=LENGTH xs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:B list`(cases "list")) THEN
  ASM_REWRITE_TAC[SOURCE_ZIP;LENGTH;LE_0;LE_SUC]);;
let SOURCE_CHECKED_CLASS_FER_CORE_SCOPES = prove
 (`!r env g p incoming classes gens.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming classes=INR gens ==>
   source_envScoped(source_classFeR p(source_genClasses g)gens classes env) /\
   source_rulesScoped(source_classFeR p(source_genClasses g)gens classes env) /\
   source_ruleRhsScoped(source_classFeR p(source_genClasses g)gens classes env) /\
   source_projectionScoped(source_classFeR p(source_genClasses g)gens classes env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CLASS_FER] THEN
  MATCH_MP_TAC SOURCE_BARE_FOLD_CORE_SCOPES THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN CONJ_TAC THENL
   [REWRITE_TAC[ALL_MAP;o_DEF;FST] THEN
    MP_TAC(ISPECL[`gens:constant_val list`;`classes:num list`;
     `\cv.source_closedWithParams(cv_lparams cv)(cv_type cv)`;`\c:num.T`]SOURCE_ZIP_ALL) THEN
    ASM_MESON_TAC[SOURCE_CLASS_REC_TYPES_SCOPED;ALL_T;ALL_MEM];ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[LENGTH_MAP] THEN DISCH_TAC THEN
  SUBGOAL_THEN `j<LENGTH(gens:constant_val list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ZIP_LENGTH_LEFT_BOUND;ARITH_RULE `j<n /\ n<=m ==> j<m`];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CHECKED_REC_PREFIX_BOUND THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`g:source_class_gen`;`incoming:constant_val list`;
   `classes:num list`;`gens:constant_val list`;`EL j(gens:constant_val list)`] THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN]);;
let SOURCE_ACTUAL_CACHED_RULE_TAIL = new_definition
 `source_actualCachedRuleTail fuel mode exclusive key fe p g gens classes=
   let feR=source_indexedClassFeROverlay p(source_genClasses g)gens classes fe in
   source_cachedBind source_cachedFlush(\unused.
   source_cachedBind(source_actualCachedClassRecsRulesOk gens fuel mode exclusive key fe feR g
    (source_classRecOf classes gens)classes)(\out.
   source_cachedBind source_cachedFlush(\unused.source_cachedPure out)))`;;
let SOURCE_ACTUAL_CACHED_RULE_TAIL_SIMULATION = prove
 (`!fuel mode exclusive key before p g incoming gens classes st out next.
   source_fullTablesWF before /\ source_envScoped(source_flattenEnv before) /\
   source_rulesScoped(source_flattenEnv before) /\ source_ruleRhsScoped(source_flattenEnv before) /\
   source_projectionScoped(source_flattenEnv before) /\ source_cachedResidue st /\
   source_fuelRuns(\f.source_classRecTysOk(source_pureKnot mode f)(source_flattenEnv before)g
    (source_blockK p)(source_bs_recs p)incoming classes)gens /\
   source_actualCachedRuleTail fuel mode exclusive key(source_indexedMake before)p g gens classes st=INR(out,next) ==>
   (!nextEnv.source_cachedOK mode nextEnv next) /\ source_cachedResidue next /\
   source_fuelRuns(\f.source_classRecsRulesOk(source_pureKnot mode f)(source_flattenEnv before)
    (source_classFeR p(source_genClasses g)gens classes(source_flattenEnv before))g
    (source_classRecOf classes gens)gens classes)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_envScoped(source_classFeR p(source_genClasses g)gens classes(source_flattenEnv before)) /\
   source_rulesScoped(source_classFeR p(source_genClasses g)gens classes(source_flattenEnv before)) /\
   source_ruleRhsScoped(source_classFeR p(source_genClasses g)gens classes(source_flattenEnv before)) /\
   source_projectionScoped(source_classFeR p(source_genClasses g)gens classes(source_flattenEnv before))`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CHECKED_CLASS_FER_CORE_SCOPES;SOURCE_FUEL_RUNS];ALL_TAC] THEN
  SUBGOAL_THEN `?middle.source_actualCachedClassRecsRulesOk gens fuel mode exclusive key
    (source_indexedMake before)(source_indexedClassFeROverlay p(source_genClasses g)gens classes(source_indexedMake before))g
    (source_classRecOf classes gens)classes(source_cachedFlushed st)=INR(out,middle) /\ next=source_cachedFlushed middle`
   (X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_RULE_TAIL;LET_DEF;LET_END_DEF;
     SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_FLUSH_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `(!middleEnv.source_cachedOK mode middleEnv middle) /\
   source_fuelRuns(\f.source_classRecsRulesOk(source_pureKnot mode f)(source_flattenEnv before)
    (source_classFeR p(source_genClasses g)gens classes(source_flattenEnv before))g
    (source_classRecOf classes gens)gens classes)out`
   STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACTUAL_CACHED_CLASS_RECS_RULES_SIMULATION THEN
    MAP_EVERY EXISTS_TAC[`fuel:num`;`exclusive:kexpr->bool`;`key:kexpr->num->num`;
     `source_indexedMake before`;
     `source_indexedClassFeROverlay p(source_genClasses g)gens classes(source_indexedMake before)`;
     `source_cachedFlushed st`] THEN
    ASM_MESON_TAC[SOURCE_INDEXED_CLASS_FER_REFINEMENT;SOURCE_INDEXED_MAKE_FIND;
     SOURCE_FLATTEN_FIND;SOURCE_CACHED_FLUSH_OK];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_CACHED_OK_RESIDUE;SOURCE_CACHED_FLUSH_RESIDUE;SOURCE_CACHED_FLUSH_OK]);;
let source_actual_cached_rule_overlay_theorems=[
 "SOURCE_BARE_INFOS_FOLD_ENV",SOURCE_BARE_INFOS_FOLD_ENV;
 "SOURCE_INDEXED_OVERLAY_FLATTEN",SOURCE_INDEXED_OVERLAY_FLATTEN;
 "SOURCE_FIND_CONST_APPEND_EXACT",SOURCE_FIND_CONST_APPEND_EXACT;
 "SOURCE_INDEXED_OVERLAY_CANONICAL_FIND",SOURCE_INDEXED_OVERLAY_CANONICAL_FIND;
 "SOURCE_INDEXED_OVERLAY_CANONICAL_TABLE",SOURCE_INDEXED_OVERLAY_CANONICAL_TABLE;
 "SOURCE_INDEXED_OVERLAY_CANONICAL_WF",SOURCE_INDEXED_OVERLAY_CANONICAL_WF;
 "SOURCE_INDEXED_OVERLAY_CANONICAL_PROJ",SOURCE_INDEXED_OVERLAY_CANONICAL_PROJ;
 "SOURCE_INDEXED_CLASS_FER_REFINEMENT",SOURCE_INDEXED_CLASS_FER_REFINEMENT;
 "SOURCE_BARE_FOLD_CORE_SCOPES",SOURCE_BARE_FOLD_CORE_SCOPES;
 "SOURCE_ZIP_LENGTH_LEFT_BOUND",SOURCE_ZIP_LENGTH_LEFT_BOUND;
 "SOURCE_CHECKED_CLASS_FER_CORE_SCOPES",SOURCE_CHECKED_CLASS_FER_CORE_SCOPES;
 "SOURCE_ACTUAL_CACHED_RULE_TAIL_SIMULATION",SOURCE_ACTUAL_CACHED_RULE_TAIL_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED RULE OVERLAY VERIFIED] %s\n%!" name)source_actual_cached_rule_overlay_theorems;;
