(* Freshness comes from the actual name lookup guards. These are primitive
   and ordinary split-install branches; generated, basis and quotient
   installation must still be joined from their own literal source runs. *)
open Con_leche;;
open Source_indexed_push_chain;;
open Source_indexed_env;;
open Source_table_records;;
open Source_declaration_checks;;
open Source_split_checks;;
open Source_split_install;;
open Source_inference;;
open Source_lambda;;
let SOURCE_INDEXED_FRESH_NAMES = new_definition
 `source_indexedFreshNames env names <=> source_nameNodup names /\
   ALL(\n. source_fullFind env n=NONE)names`;;
let SOURCE_INDEXED_FRESH_NAMES_STEP = prove
 (`!env ci names. source_indexedFreshNames env(CONS(ci_name ci)names) ==>
   source_indexedFreshNames(source_fullAddConst ci env)names`,
  REWRITE_TAC[SOURCE_INDEXED_FRESH_NAMES;SOURCE_NAME_NODUP;ALL;
    SOURCE_FULL_FIND;SOURCE_FULL_ADD_CONST;SOURCE_FULL_CONSTS;find_const;GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_INDEXED_CHAIN_PUSH_ALL = prove
 (`!cs before fe. source_indexedPushChain before fe /\
   source_indexedFreshNames(source_indexedEnv fe)(MAP ci_name cs) ==>
   source_indexedPushChain before(source_indexedPushAll cs fe)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_INDEXED_PUSH_ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_INDEXED_PUSH_ALL] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_INDEXED_CHAIN_PUSH THEN
    ASM_MESON_TAC[SOURCE_INDEXED_FRESH_NAMES;MAP;ALL;SOURCE_INDEXED_CHAIN_FIND];
    REWRITE_TAC[SOURCE_INDEXED_PUSH;SOURCE_INDEXED_ENV] THEN
    MATCH_MP_TAC SOURCE_INDEXED_FRESH_NAMES_STEP THEN
    ASM_REWRITE_TAC[GSYM MAP]]);;
let SOURCE_INDEXED_COMMON_CHECK_PUSH = prove
 (`!r before fe cv ci. source_indexedPushChain before fe /\ ci_name ci=cv_name cv /\
   source_checkConstantVal r(source_flattenEnv(source_indexedEnv fe))cv=INR T ==>
   source_indexedPushChain before(source_indexedPush fe ci)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_INDEXED_CHAIN_PUSH THEN
  ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN;SOURCE_INDEXED_CHAIN_FIND;SOURCE_FLATTEN_FIND]);;
let SOURCE_INDEXED_SPLIT_HEADER_PUSH = prove
 (`!before fe cv ci x. source_indexedPushChain before fe /\ ci_name ci=cv_name cv /\
   source_splitInstallHeader(source_flattenEnv(source_indexedEnv fe))cv=INR x ==>
   source_indexedPushChain before(source_indexedPush fe ci)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_INDEXED_CHAIN_PUSH THEN
  ASM_MESON_TAC[SOURCE_SPLIT_HEADER_RUN;SOURCE_INDEXED_CHAIN_FIND;SOURCE_FLATTEN_FIND]);;
let SOURCE_INDEXED_SPLIT_HEADER_MAKE = prove
 (`!before env cv ci x. source_indexedPushChain before(source_indexedMake env) /\
   ci_name ci=cv_name cv /\ source_splitInstallHeader(source_flattenEnv env)cv=INR x ==>
   source_indexedPushChain before(source_indexedMake(source_fullAddConst ci env))`,
  MESON_TAC[SOURCE_INDEXED_SPLIT_HEADER_PUSH;SOURCE_INDEXED_MAKE_ENV;SOURCE_INDEXED_PUSH_MAKE]);;
let SOURCE_INDEXED_SPLIT_THEOREM_CHAIN = prove
 (`!r pins i env pending cv value out pending' before.
   source_indexedPushChain before(source_indexedMake env) /\
   source_splitInstallStep r pins i env pending(DeclThm cv value)=INR(out,pending') ==>
   source_indexedPushChain before(source_indexedMake out)`,
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_STEP;SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[SOURCE_INDEXED_SPLIT_HEADER_MAKE;ci_name]);;
let SOURCE_INDEXED_SPLIT_DEFINITION_CHAIN = prove
 (`!r pins i env pending cv value hint out pending' before.
   source_indexedPushChain before(source_indexedMake env) /\
   ~MEM(cv_name cv)source_natOpNames /\ ~MEM(cv_name cv)source_natWfNames /\
   source_splitInstallStep r pins i env pending(DeclDefn cv value hint)=INR(out,pending') ==>
   source_indexedPushChain before(source_indexedMake out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_splitInstallStep r pins i env pending(DeclDefn cv value hint)=INR(out,pending')` THEN
  ASM_REWRITE_TAC[SOURCE_SPLIT_INSTALL_STEP;SOURCE_SPLIT_INSTALL_GUARDS;SOURCE_BIND_SUCCESS;
    injectivity "sum";PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[SOURCE_INDEXED_SPLIT_HEADER_MAKE;ci_name]);;
let SOURCE_INDEXED_SPLIT_OPAQUE_CHAIN = prove
 (`!r pins i env pending cv value out pending' before.
   source_indexedPushChain before(source_indexedMake env) /\
   ~MEM(cv_name cv)source_reduceOpNames /\
   source_splitInstallStep r pins i env pending(DeclOpaque cv value)=INR(out,pending') ==>
   source_indexedPushChain before(source_indexedMake out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_splitInstallStep r pins i env pending(DeclOpaque cv value)=INR(out,pending')` THEN
  ASM_REWRITE_TAC[SOURCE_SPLIT_INSTALL_STEP;SOURCE_SPLIT_INSTALL_GUARDS;SOURCE_BIND_SUCCESS;
    injectivity "sum";PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[SOURCE_INDEXED_SPLIT_HEADER_MAKE;ci_name]);;
let source_indexed_guarded_pushes_theorems=[
 "SOURCE_INDEXED_FRESH_NAMES_STEP",SOURCE_INDEXED_FRESH_NAMES_STEP;
 "SOURCE_INDEXED_CHAIN_PUSH_ALL",SOURCE_INDEXED_CHAIN_PUSH_ALL;
 "SOURCE_INDEXED_COMMON_CHECK_PUSH",SOURCE_INDEXED_COMMON_CHECK_PUSH;
 "SOURCE_INDEXED_SPLIT_HEADER_PUSH",SOURCE_INDEXED_SPLIT_HEADER_PUSH;
 "SOURCE_INDEXED_SPLIT_HEADER_MAKE",SOURCE_INDEXED_SPLIT_HEADER_MAKE;
 "SOURCE_INDEXED_SPLIT_THEOREM_CHAIN",SOURCE_INDEXED_SPLIT_THEOREM_CHAIN;
 "SOURCE_INDEXED_SPLIT_DEFINITION_CHAIN",SOURCE_INDEXED_SPLIT_DEFINITION_CHAIN;
 "SOURCE_INDEXED_SPLIT_OPAQUE_CHAIN",SOURCE_INDEXED_SPLIT_OPAQUE_CHAIN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INDEXED GUARDED PUSH VERIFIED] %s\n%!" name)source_indexed_guarded_pushes_theorems;;
