(* A literal successful commit preserves both constant and raw-table
   agreement with the frozen worker view. New tables must belong to
   the committed constants; retaining old tables alone is insufficient. *)
open Con_leche;;
open Source_indexed_env;;
open Source_indexed_worker_twins;;
open Source_indexed_frozen_slots;;
open Source_table_records;;
open Source_nest_syntax;;
let SOURCE_INDEXED_PUSH_ALL_RAW = prove
 (`!cs fe n.source_indexedRawTable(source_indexedPushAll cs fe)n=source_indexedRawTable fe n`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_INDEXED_PUSH_ALL;SOURCE_INDEXED_PUSH_READS]);;
let SOURCE_INDEXED_PUSH_TABLES_RAW = prove
 (`!Q fe n.source_indexedRawTable(source_indexedPushTables Q fe)n=
   match source_tableLast n Q with NONE -> source_indexedRawTable fe n | SOME tbl -> SOME tbl`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_INDEXED_PUSH_TABLES;SOURCE_TABLE_LAST];ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[SOURCE_INDEXED_PUSH_TABLES;SOURCE_TABLE_LAST] THEN
  STRUCT_CASES_TAC(ISPEC `source_tableLast n t`(cases "option")) THEN
  REWRITE_TAC[SOURCE_INDEXED_PUSH_READS] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_FROZEN_TABLE_LAST_NONE = prove
 (`!Q n.source_tableLast n Q=NONE <=> ALL(\tbl.~(source_tableStruct tbl=n))Q`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_TABLE_LAST;ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TABLE_LAST;ALL] THEN
  STRUCT_CASES_TAC(ISPEC `source_tableLast n t`(cases "option")) THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN
  ASM_MESON_TAC[distinctness "option"]);;
let SOURCE_FROZEN_COMMIT_TABLE_RANGE = prove
 (`!B slots v cs Q tbl.
   source_frozenCommitOK B slots v cs Q /\ MEM tbl Q ==>
   ?c k j.B(source_tableStruct tbl)=SOME(c,k,j) /\ v<=c /\ c<v+LENGTH cs`,
  REWRITE_TAC[SOURCE_FROZEN_COMMIT_OK;ALL_MEM] THEN
  MESON_TAC[SOURCE_FROZEN_SLOTS_MEMBER]);;
let SOURCE_FROZEN_COMMIT_SLOT_TABLE = prove
 (`!B slots v cs Q n c k j.
   source_frozenBaseInj B /\ source_frozenSlotsOK cs B slots Q v /\
   B n=SOME(c,k,j) /\ v<=c /\ c<v+LENGTH cs ==>
   source_frozenSlotTables slots k=SOME Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ci k' j'.MEM ci cs /\ B(ci_name ci)=SOME(c,k',j')`
    (X_CHOOSE_THEN `ci:constant_info`(X_CHOOSE_THEN `k':num`(X_CHOOSE_THEN `j':num` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_FROZEN_SLOTS_COVER];ALL_TAC] THEN
  SUBGOAL_THEN `ci_name ci=n` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FROZEN_BASE_INJ];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_FROZEN_SLOTS_MEMBER;injectivity "option";PAIR_EQ]);;
let SOURCE_FROZEN_COMMIT_RAW_TRANSITION = prove
 (`!B slots v cs Q n.source_frozenBaseInj B /\ source_frozenCommitOK B slots v cs Q ==>
   source_frozenBaseTable(SourceFrozenBase B slots(v+LENGTH cs))n=
   match source_tableLast n Q with
    NONE -> source_frozenBaseTable(SourceFrozenBase B slots v)n | SOME tbl -> SOME tbl`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!tbl.MEM tbl Q /\ source_tableStruct tbl=n ==>
    ?c k j.B n=SOME(c,k,j) /\ v<=c /\ c<v+LENGTH(cs:constant_info list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FROZEN_COMMIT_TABLE_RANGE];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `B(n:kname):(num#num#num)option`(cases "option")) THENL
   [SUBGOAL_THEN `source_tableLast n Q=NONE` ASSUME_TAC THENL
     [REWRITE_TAC[SOURCE_FROZEN_TABLE_LAST_NONE;ALL_MEM] THEN ASM_MESON_TAC[distinctness "option"];
      ASM_REWRITE_TAC[SOURCE_FROZEN_TABLE_SLOTS]];ALL_TAC] THEN
  MP_TAC(ISPEC `a:num#num#num`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `kj:num#num` SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `kj:num#num`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num`(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC)) THEN
  ASM_CASES_TAC `v<=c /\ c<v+LENGTH(cs:constant_info list)` THENL
   [SUBGOAL_THEN `source_frozenSlotTables slots k=SOME Q` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_FROZEN_COMMIT_SLOT_TABLE;SOURCE_FROZEN_COMMIT_OK];ALL_TAC] THEN
    SUBGOAL_THEN `~(c<v) /\ c<v+LENGTH(cs:constant_info list)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_FROZEN_TABLE_SLOTS;SOURCE_OPTION_BIND] THEN
    STRUCT_CASES_TAC(ISPEC `source_tableLast n Q`(cases "option")) THEN REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_tableLast n Q=NONE` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_FROZEN_TABLE_LAST_NONE;ALL_MEM] THEN
    ASM_MESON_TAC[injectivity "option";PAIR_EQ];ALL_TAC] THEN
  SUBGOAL_THEN `(c<v+LENGTH(cs:constant_info list) <=> c<v)` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_FROZEN_TABLE_SLOTS]);;
let SOURCE_INDEXED_FROZEN_COMMIT = prove
 (`!B slots fe cs Q.
   source_frozenBaseInj B /\ source_indexedBelow fe /\ source_indexedViewAgrees B slots fe /\
   source_frozenCommitOK B slots(source_indexedVisible fe)cs Q ==>
   source_indexedBelow(source_indexedPushTables Q(source_indexedPushAll cs fe)) /\
   source_indexedViewAgrees B slots(source_indexedPushTables Q(source_indexedPushAll cs fe))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_BELOW_PUSHES];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_INDEXED_VIEW_AGREES;SOURCE_INDEXED_PUSH_TABLES_READS;
    SOURCE_INDEXED_PUSH_ALL_VISIBLE] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_FROZEN_FIND_CHECKED_PUSHES;SOURCE_INDEXED_VIEW_AGREES;
      SOURCE_FROZEN_COMMIT_OK;SOURCE_INDEXED_PUSH_ALL_VISIBLE];ALL_TAC] THEN
  X_GEN_TAC `n:kname` THEN
  ASM_SIMP_TAC[SOURCE_FROZEN_COMMIT_RAW_TRANSITION;SOURCE_INDEXED_PUSH_TABLES_RAW;
    SOURCE_INDEXED_PUSH_ALL_RAW] THEN
  STRUCT_CASES_TAC(ISPEC `source_tableLast n Q`(cases "option")) THEN
  REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_INDEXED_VIEW_AGREES]);;
let source_indexed_frozen_commit_theorems=[
 "SOURCE_INDEXED_PUSH_ALL_RAW",SOURCE_INDEXED_PUSH_ALL_RAW;
 "SOURCE_INDEXED_PUSH_TABLES_RAW",SOURCE_INDEXED_PUSH_TABLES_RAW;
 "SOURCE_FROZEN_TABLE_LAST_NONE",SOURCE_FROZEN_TABLE_LAST_NONE;
 "SOURCE_FROZEN_COMMIT_TABLE_RANGE",SOURCE_FROZEN_COMMIT_TABLE_RANGE;
 "SOURCE_FROZEN_COMMIT_SLOT_TABLE",SOURCE_FROZEN_COMMIT_SLOT_TABLE;
 "SOURCE_FROZEN_COMMIT_RAW_TRANSITION",SOURCE_FROZEN_COMMIT_RAW_TRANSITION;
 "SOURCE_INDEXED_FROZEN_COMMIT",SOURCE_INDEXED_FROZEN_COMMIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INDEXED FROZEN COMMIT VERIFIED] %s\n%!" name)source_indexed_frozen_commit_theorems;;
