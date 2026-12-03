(* Complete fresh-chain propagation for the literal source declaration and
   split-install steps. Fuel witnesses may differ at each recorded step.
   This does not identify the cached core with these pure operations. *)
open Con_leche;;
open Source_indexed_env;;
open Source_indexed_push_chain;;
open Source_indexed_guarded_pushes;;
open Source_full_name_preservation;;
open Source_declaration_checks;;
open Source_table_records;;
open Source_split_geometry;;
open Source_split_table_fresh;;
open Source_split_run_prefix;;
open Source_split_checks;;
open Source_split_install;;
open Source_split_trace;;
open Source_fueled_run;;
open Source_fueled_split;;
open Source_inference;;
open Source_lambda;;
let SOURCE_INDEXED_FULL_DECL_CHAIN = prove
 (`!decl r pins fe out. source_checkFullDecl r pins fe decl=INR out ==>
   source_indexedPushChain fe(source_indexedMake out)`,
  REWRITE_TAC[SOURCE_INDEXED_CHAIN_MAKE;SOURCE_SPLIT_EXTENDS] THEN
  MESON_TAC[SOURCE_SPLIT_DECL_RESULT_TAIL;SOURCE_SPLIT_DECL_TABLE_FRESH;
    SOURCE_FULL_NAMES_DECLARATION;SOURCE_FULL_NAMES_UNIQUE]);;
let SOURCE_INDEXED_SPLIT_STEP_CHAIN = prove
 (`!decl r pins i fe pending out pending'.
   source_splitInstallStep r pins i fe pending decl=INR(out,pending') ==>
   source_indexedPushChain fe(source_indexedMake out)`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_STEP] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  MESON_TAC[SOURCE_INDEXED_FULL_DECL_CHAIN;SOURCE_INDEXED_SPLIT_HEADER_MAKE;
    SOURCE_INDEXED_CHAIN_REFL;SOURCE_SPLIT_INSTALL_GUARDS;SOURCE_BIND_SUCCESS;
    ci_name;toConstantVal]);;
let SOURCE_INDEXED_SPLIT_DECL_CHAIN = prove
 (`!r pins i fe pending decl j out pending'.
   source_splitInstallDecl r pins(i,fe,pending)decl=INR(j,out,pending') ==>
   source_indexedPushChain fe(source_indexedMake out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_INSTALL_DECL;FST;SND;LET_DEF;LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "sum"] THEN
  STRUCT_CASES_TAC(ISPEC `source_splitInstallStep r pins i fe pending decl`(cases "sum")) THEN
  REWRITE_TAC[distinctness "sum";injectivity "sum";PAIR_EQ] THEN
  MESON_TAC[SOURCE_INDEXED_SPLIT_STEP_CHAIN;PAIR]);;
let SOURCE_INDEXED_FUELED_RUN_CHAIN = prove
 (`!ds mode pins fe out. source_fueledRun mode pins ds fe out ==>
   source_indexedPushChain fe(source_indexedMake out)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_FUELED_RUN_NIL] THEN MESON_TAC[SOURCE_INDEXED_CHAIN_REFL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FUELED_RUN_CONS] THEN
  MESON_TAC[SOURCE_INDEXED_FULL_DECL_CHAIN;SOURCE_INDEXED_CHAIN_TRANS;SOURCE_INDEXED_MAKE_ENV]);;
let SOURCE_INDEXED_FUELED_SPLIT_CHAIN = prove
 (`!ds mode pins i fe pending j out pending'.
   source_fueledSplitRun mode pins ds(i,fe,pending)(j,out,pending') ==>
   source_indexedPushChain fe(source_indexedMake out)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_FUELED_SPLIT_NIL;PAIR_EQ] THEN MESON_TAC[SOURCE_INDEXED_CHAIN_REFL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FUELED_SPLIT_CONS] THEN
  DISCH_THEN(X_CHOOSE_THEN `fuel:num`
   (X_CHOOSE_THEN `mid:num#source_full_env#source_split_pending list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_indexedPushChain fe
    (source_indexedMake(FST(SND(mid:num#source_full_env#source_split_pending list))))`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_SPLIT_DECL_CHAIN;PAIR];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`mode:source_mode`;`pins:nat_pin_set list`;
    `FST(mid:num#source_full_env#source_split_pending list)`;
    `FST(SND(mid:num#source_full_env#source_split_pending list))`;
    `SND(SND(mid:num#source_full_env#source_split_pending list))`;
    `j:num`;`out:source_full_env`;`pending':source_split_pending list`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[PAIR];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_INDEXED_CHAIN_TRANS;SOURCE_INDEXED_MAKE_ENV]);;
let SOURCE_INDEXED_FUELED_SPLIT_NODUP = prove
 (`!mode pins ds i pending j out pending'.
   source_fueledSplitRun mode pins ds(i,source_fullEmpty,pending)(j,out,pending') ==>
   source_fullNamesUnique out`,
  REWRITE_TAC[SOURCE_FULL_NAMES_UNIQUE] THEN
  MESON_TAC[SOURCE_INDEXED_FUELED_SPLIT_CHAIN;SOURCE_INDEXED_CHAIN_EMPTY_NODUP;SOURCE_INDEXED_MAKE_ENV]);;
let SOURCE_INDEXED_FUELED_SPLIT_PREFIX = prove
 (`!mode pins ds i before pending j after pending'.
   source_fullTablesWF before /\ source_fullNamesUnique before /\
   source_fueledSplitRun mode pins ds(i,before,pending)(j,after,pending') ==>
   (!n. source_indexedFind(source_indexedRestrict(source_indexedMake after)
      (LENGTH(source_fullConsts before)))n=source_fullFind before n) /\
   (!n. source_indexedFindTable(source_indexedRestrict(source_indexedMake after)
      (LENGTH(source_fullConsts before)))n=source_fullFindTable before n) /\
   (!n field. source_indexedFindProj(source_indexedRestrict(source_indexedMake after)
      (LENGTH(source_fullConsts before)))n field=source_fullFindProj before n field)`,
  REWRITE_TAC[SOURCE_FULL_NAMES_UNIQUE] THEN
  MESON_TAC[SOURCE_INDEXED_FUELED_SPLIT_CHAIN;SOURCE_INDEXED_CHAIN_PREFIX]);;
let source_indexed_full_chain_theorems=[
 "SOURCE_INDEXED_FULL_DECL_CHAIN",SOURCE_INDEXED_FULL_DECL_CHAIN;
 "SOURCE_INDEXED_SPLIT_STEP_CHAIN",SOURCE_INDEXED_SPLIT_STEP_CHAIN;
 "SOURCE_INDEXED_SPLIT_DECL_CHAIN",SOURCE_INDEXED_SPLIT_DECL_CHAIN;
 "SOURCE_INDEXED_FUELED_RUN_CHAIN",SOURCE_INDEXED_FUELED_RUN_CHAIN;
 "SOURCE_INDEXED_FUELED_SPLIT_CHAIN",SOURCE_INDEXED_FUELED_SPLIT_CHAIN;
 "SOURCE_INDEXED_FUELED_SPLIT_NODUP",SOURCE_INDEXED_FUELED_SPLIT_NODUP;
 "SOURCE_INDEXED_FUELED_SPLIT_PREFIX",SOURCE_INDEXED_FUELED_SPLIT_PREFIX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INDEXED FULL CHAIN VERIFIED] %s\n%!" name)source_indexed_full_chain_theorems;;
