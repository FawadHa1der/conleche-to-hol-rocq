(* All rule records read the constructor environment before the first
   index push. The records are then pushed head first, as in CheckerC. *)
open Con_leche;;
open Source_rec_store;;
open Source_block_shape;;
open Source_class_records;;
open Source_table_records;;
open Source_indexed_env;;
open Source_indexed_lookup_v2;;
open Source_indexed_split_boundary_v2;;
let SOURCE_BLOCK_REC_INFOS_TF = new_recursive_definition list_RECURSION
 `(!find p i.source_blockRecInfosTF [] find p i=[]) /\
  (!q rest find p i.source_blockRecInfosTF(CONS q rest)find p i=
   CONS(CIRec(FST q)(source_majorIdxAt p i)(source_rulePrefixAt p i)
    (source_tgtStoredRules find(FST q)(source_rulePrefixAt p i)(FST(SND q))(SND(SND q))))
    (source_blockRecInfosTF rest find p(SUC i)))`;;
let SOURCE_BLOCK_REC_INFOS_TF_FOLD = prove
 (`!rows find p i env.source_consBlockRecsT find p i rows env=
   MK_env(APPEND(REVERSE(source_blockRecInfosTF rows find p i))(env_consts env))(env_tables env)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `env:kenv`(cases "kenv")) THEN
    REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T;SOURCE_BLOCK_REC_INFOS_TF;REVERSE;APPEND;env_consts;env_tables];
    ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T;SOURCE_BLOCK_REC_INFOS_TF;
     REVERSE;APPEND_ASSOC;APPEND;env_consts;env_tables]]);;
let SOURCE_INDEXED_STORED_RECS_CANONICAL = prove
 (`!rows p i before.
   source_indexedPushAll(source_blockRecInfosTF rows(source_indexedFind(source_indexedMake before))p i)
    (source_indexedMake before)=
   source_indexedMake(source_fullSetConsts(env_consts(source_consBlockRecsT
    (Env_find(source_flattenEnv before))p i rows(source_flattenEnv before)))before)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `source_indexedFind(source_indexedMake before)=Env_find(source_flattenEnv before)`
   SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;SOURCE_INDEXED_MAKE_FIND;SOURCE_FLATTEN_FIND];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_INDEXED_PUSHES_CANONICAL;SOURCE_BLOCK_REC_INFOS_TF_FOLD;
   SOURCE_FULL_SET_CONSTS;env_consts;SOURCE_FLATTEN_ENV;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES]);;
let source_actual_cached_rec_store_theorems=[
 "SOURCE_BLOCK_REC_INFOS_TF_FOLD",SOURCE_BLOCK_REC_INFOS_TF_FOLD;
 "SOURCE_INDEXED_STORED_RECS_CANONICAL",SOURCE_INDEXED_STORED_RECS_CANONICAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED REC STORE VERIFIED] %s\n%!" name)source_actual_cached_rec_store_theorems;;
