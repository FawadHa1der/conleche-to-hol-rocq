(* Operational fresh-push invariant from Verify/Cached/PushChain.lean.
   It describes the result of literal index updates; it is not an extra
   acceptance condition or a semantic premise of the installer. *)
open Con_leche;;
open Source_indexed_env;;
open Source_indexed_lookup_v2;;
open Source_table_records;;
open Source_declaration_checks;;
open Source_split_geometry;;
open Source_split_table_fresh;;
open Source_split_run_prefix;;
open Source_split_view;;
let SOURCE_INDEXED_PUSH_CHAIN = new_definition
 `source_indexedPushChain before fe <=>
   fe=source_indexedMake(source_indexedEnv fe) /\
   source_splitExtends before(source_indexedEnv fe) /\
   (source_nameNodup(MAP ci_name(source_fullConsts before)) ==>
    source_nameNodup(MAP ci_name(source_fullConsts(source_indexedEnv fe))))`;;
let SOURCE_INDEXED_FIND_NONE_NAMES = prove
 (`!cs n. find_const cs n=NONE <=> ~MEM n(MAP ci_name cs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[find_const;MAP;MEM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_INDEXED_CHAIN_MAKE = prove
 (`!before env. source_indexedPushChain before(source_indexedMake env) <=>
   source_splitExtends before env /\
   (source_nameNodup(MAP ci_name(source_fullConsts before)) ==>
    source_nameNodup(MAP ci_name(source_fullConsts env)))`,
  REWRITE_TAC[SOURCE_INDEXED_PUSH_CHAIN;SOURCE_INDEXED_MAKE_ENV]);;
let SOURCE_INDEXED_CHAIN_REFL = prove
 (`!env. source_indexedPushChain env(source_indexedMake env)`,
  REWRITE_TAC[SOURCE_INDEXED_CHAIN_MAKE;SOURCE_SPLIT_EXTENDS_REFL]);;
let SOURCE_INDEXED_CHAIN_CANONICAL = prove
 (`!before fe. source_indexedPushChain before fe ==>
   fe=source_indexedMake(source_indexedEnv fe)`,
  SIMP_TAC[SOURCE_INDEXED_PUSH_CHAIN]);;
let SOURCE_INDEXED_CHAIN_FIND = prove
 (`!before fe n. source_indexedPushChain before fe ==>
   source_indexedFind fe n=source_fullFind(source_indexedEnv fe)n`,
  MESON_TAC[SOURCE_INDEXED_CHAIN_CANONICAL;SOURCE_INDEXED_MAKE_FIND]);;
let SOURCE_INDEXED_CHAIN_NODUP = prove
 (`!before fe. source_indexedPushChain before fe /\
   source_nameNodup(MAP ci_name(source_fullConsts before)) ==>
   source_nameNodup(MAP ci_name(source_fullConsts(source_indexedEnv fe)))`,
  SIMP_TAC[SOURCE_INDEXED_PUSH_CHAIN]);;
let SOURCE_INDEXED_CHAIN_FIND_NONE = prove
 (`!before fe n. source_indexedPushChain before fe /\ source_indexedFind fe n=NONE ==>
   source_fullFind before n=NONE`,
  MESON_TAC[SOURCE_INDEXED_PUSH_CHAIN;SOURCE_INDEXED_CHAIN_FIND;
    SOURCE_SPLIT_EXTENDS;SOURCE_SPLIT_FULL_TAIL_HIDDEN]);;
let SOURCE_INDEXED_CONST_EXTENDS = prove
 (`!before env ci. source_splitExtends before env ==>
   source_splitExtends before(source_fullAddConst ci env)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_EXTENDS] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPLIT_FULL_TAIL_TRANS;SOURCE_SPLIT_FULL_ADD_CONST_TAIL];
    MATCH_MP_TAC SOURCE_SPLIT_TABLE_TAIL_TRANS THEN EXISTS_TAC `env:source_full_env` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_SPLIT_TABLE_TAIL_SAME THEN
    REWRITE_TAC[SOURCE_FULL_ADD_CONST;SOURCE_FULL_TABLES]]);;
let SOURCE_INDEXED_TABLE_EXTENDS = prove
 (`!before env tbl. source_splitExtends before env /\ source_fullFind before(source_tableStruct tbl)=NONE ==>
   source_splitExtends before(source_fullAddTable tbl env)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_EXTENDS] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPLIT_FULL_TAIL_TRANS;SOURCE_SPLIT_FULL_ADD_TABLE_TAIL];
    ASM_MESON_TAC[SOURCE_SPLIT_TABLE_TAIL_TRANS;SOURCE_SPLIT_TABLE_TAIL_ADD]]);;
let SOURCE_INDEXED_CHAIN_PUSH = prove
 (`!before fe ci. source_indexedPushChain before fe /\ source_indexedFind fe(ci_name ci)=NONE ==>
   source_indexedPushChain before(source_indexedPush fe ci)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedPush fe ci=source_indexedMake(source_fullAddConst ci(source_indexedEnv fe))`
    SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_CHAIN_CANONICAL;SOURCE_INDEXED_PUSH_MAKE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_INDEXED_CHAIN_MAKE] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_PUSH_CHAIN;SOURCE_INDEXED_CONST_EXTENDS];
    DISCH_TAC THEN REWRITE_TAC[SOURCE_FULL_ADD_CONST;SOURCE_FULL_CONSTS;MAP;SOURCE_NAME_NODUP] THEN
    ASM_MESON_TAC[SOURCE_INDEXED_CHAIN_NODUP;SOURCE_INDEXED_CHAIN_FIND;
      SOURCE_FULL_FIND;SOURCE_INDEXED_FIND_NONE_NAMES]]);;
let SOURCE_INDEXED_CHAIN_PUSH_TABLE = prove
 (`!before fe tbl. source_indexedPushChain before fe /\ source_fullFind before(source_tableStruct tbl)=NONE ==>
   source_indexedPushChain before(source_indexedPushTable fe tbl)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedPushTable fe tbl=source_indexedMake(source_fullAddTable tbl(source_indexedEnv fe))`
    SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_CHAIN_CANONICAL;SOURCE_INDEXED_PUSH_TABLE_MAKE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_INDEXED_CHAIN_MAKE;SOURCE_FULL_ADD_TABLE;SOURCE_FULL_CONSTS] THEN
  ASM_MESON_TAC[SOURCE_INDEXED_PUSH_CHAIN;SOURCE_INDEXED_TABLE_EXTENDS;
    SOURCE_FULL_ADD_TABLE;SOURCE_FULL_CONSTS]);;
let SOURCE_INDEXED_CHAIN_TRANS = prove
 (`!before mid after. source_indexedPushChain before mid /\
   source_indexedPushChain(source_indexedEnv mid)after ==> source_indexedPushChain before after`,
  REWRITE_TAC[SOURCE_INDEXED_PUSH_CHAIN] THEN MESON_TAC[SOURCE_SPLIT_EXTENDS_TRANS]);;
let SOURCE_INDEXED_CHAIN_EMPTY_NODUP = prove
 (`!fe. source_indexedPushChain source_fullEmpty fe ==>
   source_nameNodup(MAP ci_name(source_fullConsts(source_indexedEnv fe)))`,
  MESON_TAC[SOURCE_INDEXED_CHAIN_NODUP;SOURCE_FULL_EMPTY;SOURCE_FULL_CONSTS;MAP;SOURCE_NAME_NODUP]);;
let SOURCE_INDEXED_CHAIN_PREFIX = prove
 (`!before fe. source_indexedPushChain before fe /\ source_fullTablesWF before /\
   source_nameNodup(MAP ci_name(source_fullConsts before)) ==>
   (!n. source_indexedFind(source_indexedRestrict fe(LENGTH(source_fullConsts before)))n=source_fullFind before n) /\
   (!n. source_indexedFindTable(source_indexedRestrict fe(LENGTH(source_fullConsts before)))n=source_fullFindTable before n) /\
   (!n i. source_indexedFindProj(source_indexedRestrict fe(LENGTH(source_fullConsts before)))n i=source_fullFindProj before n i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_splitView(source_indexedEnv fe)(LENGTH(source_fullConsts before))=before`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_PUSH_CHAIN;SOURCE_SPLIT_EXTENDS;SOURCE_SPLIT_FULL_TAIL;
     SOURCE_SPLIT_TABLE_TAIL;SOURCE_SPLIT_PREFIX_EXACT];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_INDEXED_CHAIN_CANONICAL;SOURCE_INDEXED_CHAIN_NODUP;
    SOURCE_INDEXED_RESTRICT_FIND;SOURCE_INDEXED_RESTRICT_TABLE;SOURCE_INDEXED_RESTRICT_PROJ]);;
let source_indexed_push_chain_theorems=[
 "SOURCE_INDEXED_FIND_NONE_NAMES",SOURCE_INDEXED_FIND_NONE_NAMES;
 "SOURCE_INDEXED_CHAIN_MAKE",SOURCE_INDEXED_CHAIN_MAKE;
 "SOURCE_INDEXED_CHAIN_REFL",SOURCE_INDEXED_CHAIN_REFL;
 "SOURCE_INDEXED_CHAIN_CANONICAL",SOURCE_INDEXED_CHAIN_CANONICAL;
 "SOURCE_INDEXED_CHAIN_FIND",SOURCE_INDEXED_CHAIN_FIND;
 "SOURCE_INDEXED_CHAIN_NODUP",SOURCE_INDEXED_CHAIN_NODUP;
 "SOURCE_INDEXED_CHAIN_FIND_NONE",SOURCE_INDEXED_CHAIN_FIND_NONE;
 "SOURCE_INDEXED_CONST_EXTENDS",SOURCE_INDEXED_CONST_EXTENDS;
 "SOURCE_INDEXED_TABLE_EXTENDS",SOURCE_INDEXED_TABLE_EXTENDS;
 "SOURCE_INDEXED_CHAIN_PUSH",SOURCE_INDEXED_CHAIN_PUSH;
 "SOURCE_INDEXED_CHAIN_PUSH_TABLE",SOURCE_INDEXED_CHAIN_PUSH_TABLE;
 "SOURCE_INDEXED_CHAIN_TRANS",SOURCE_INDEXED_CHAIN_TRANS;
 "SOURCE_INDEXED_CHAIN_EMPTY_NODUP",SOURCE_INDEXED_CHAIN_EMPTY_NODUP;
 "SOURCE_INDEXED_CHAIN_PREFIX",SOURCE_INDEXED_CHAIN_PREFIX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INDEXED PUSH CHAIN VERIFIED] %s\n%!" name)source_indexed_push_chain_theorems;;
