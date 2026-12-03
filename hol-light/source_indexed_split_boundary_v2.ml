(* Boundary using the separately corrected indexed lookup module. *)
(* The actual two-phase run supplies prefix geometry; canonical indexing
   and the independently required final name uniqueness supply lookup
   agreement at the precise recorded visibility counter. *)
open Con_leche;;
open Source_table_records;;
open Source_fueled_split;;
open Source_indexed_env;;
open Source_indexed_lookup_v2;;
open Source_split_run_prefix;;
open Source_split_geometry;;
open Source_split_table_fresh;;
let SOURCE_INDEXED_FUELED_RUN_PREFIX = prove
 (`!mode pins ds i before pend j after pend'.
   source_fullTablesWF before /\ source_nameNodup(MAP ci_name(source_fullConsts after)) /\
   source_fueledSplitRun mode pins ds(i,before,pend)(j,after,pend') ==>
   (!n. source_indexedFind(source_indexedRestrict(source_indexedMake after)(LENGTH(source_fullConsts before)))n=
      source_fullFind before n) /\
   (!n. source_indexedFindTable(source_indexedRestrict(source_indexedMake after)(LENGTH(source_fullConsts before)))n=
      source_fullFindTable before n) /\
   (!n k. source_indexedFindProj(source_indexedRestrict(source_indexedMake after)(LENGTH(source_fullConsts before)))n k=
      source_fullFindProj before n k)`,
  MESON_TAC[SOURCE_FUELED_SPLIT_PREFIX;SOURCE_INDEXED_RESTRICT_FIND;SOURCE_INDEXED_RESTRICT_TABLE;
    SOURCE_INDEXED_RESTRICT_PROJ]);;
let SOURCE_INDEXED_PUSHES_CANONICAL = prove
 (`!xs env. source_indexedPushAll xs(source_indexedMake env)=
   source_indexedMake(SourceFullEnv(APPEND(REVERSE xs)(source_fullConsts env))(source_fullTables env))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_INDEXED_PUSH_ALL;REVERSE;APPEND;SOURCE_FULL_ENV_REBUILD];ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[SOURCE_INDEXED_PUSH_ALL;SOURCE_INDEXED_PUSH_MAKE;
    SOURCE_FULL_ADD_CONST;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES;REVERSE;APPEND_ASSOC;APPEND]);;
let SOURCE_INDEXED_TABLES_CANONICAL = prove
 (`!ts env. source_indexedPushTables ts(source_indexedMake env)=
   source_indexedMake(SourceFullEnv(source_fullConsts env)(APPEND(REVERSE ts)(source_fullTables env)))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_INDEXED_PUSH_TABLES;REVERSE;APPEND;SOURCE_FULL_ENV_REBUILD];ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[SOURCE_INDEXED_PUSH_TABLES;SOURCE_INDEXED_PUSH_TABLE_MAKE;
    SOURCE_FULL_ADD_TABLE;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES;REVERSE;APPEND_ASSOC;APPEND]);;
let source_indexed_split_boundary_theorems=[
 "SOURCE_INDEXED_FUELED_RUN_PREFIX",SOURCE_INDEXED_FUELED_RUN_PREFIX;
 "SOURCE_INDEXED_PUSHES_CANONICAL",SOURCE_INDEXED_PUSHES_CANONICAL;
 "SOURCE_INDEXED_TABLES_CANONICAL",SOURCE_INDEXED_TABLES_CANONICAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INDEXED SPLIT BOUNDARY VERIFIED] %s\n%!" name)source_indexed_split_boundary_theorems;;
