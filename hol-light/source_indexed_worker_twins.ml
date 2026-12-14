(* ViewCongr's operational twin invariant. Lookup equality alone is not
   preserved by push: hidden local entries could become visible. Below
   rules those entries out, exactly as the source commit discipline does. *)
open Con_leche;;
open Source_indexed_env;;
open Source_table_records;;
let SOURCE_INDEXED_BELOW = new_definition
 `source_indexedBelow fe <=> source_indexedOverlay fe=[] /\
   !n c ci.source_indexedMap fe n=SOME(c,ci) ==> c<source_indexedVisible fe`;;
let SOURCE_INDEXED_BELOW_EMPTY = prove
 (`source_indexedBelow(source_indexedMake source_fullEmpty)`,
  REWRITE_TAC[SOURCE_INDEXED_BELOW;SOURCE_INDEXED_MAKE;SOURCE_INDEXED_OVERLAY;
    SOURCE_INDEXED_MAP;SOURCE_FULL_EMPTY;SOURCE_FULL_CONSTS;SOURCE_INDEX_BUILD;
    distinctness "option"]);;
let SOURCE_INDEXED_BELOW_PUSH = prove
 (`!fe ci.source_indexedBelow fe ==> source_indexedBelow(source_indexedPush fe ci)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INDEXED_BELOW;SOURCE_INDEXED_PUSH;
    SOURCE_INDEXED_OVERLAY;SOURCE_INDEXED_MAP;SOURCE_INDEXED_VISIBLE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[injectivity "option";PAIR_EQ] THEN
  ASM_MESON_TAC[ARITH_RULE `v<v+1`;ARITH_RULE `c<v ==> c<v+1`]);;
let SOURCE_INDEXED_BELOW_TABLE = prove
 (`!fe tbl.source_indexedBelow fe ==> source_indexedBelow(source_indexedPushTable fe tbl)`,
  REWRITE_TAC[SOURCE_INDEXED_BELOW;SOURCE_INDEXED_PUSH_TABLE;SOURCE_INDEXED_OVERLAY;
    SOURCE_INDEXED_MAP;SOURCE_INDEXED_VISIBLE]);;
let SOURCE_INDEXED_BELOW_PUSHES = prove
 (`(!cs fe.source_indexedBelow fe ==> source_indexedBelow(source_indexedPushAll cs fe)) /\
   (!ts fe.source_indexedBelow fe ==> source_indexedBelow(source_indexedPushTables ts fe))`,
  CONJ_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_PUSH_ALL;SOURCE_INDEXED_PUSH_TABLES] THEN
  ASM_MESON_TAC[SOURCE_INDEXED_BELOW_PUSH;SOURCE_INDEXED_BELOW_TABLE]);;
let SOURCE_INDEXED_BELOW_FIND_PUSH = prove
 (`!fe ci n.source_indexedBelow fe ==>
   source_indexedFind(source_indexedPush fe ci)n=
    if ci_name ci=n then SOME ci else source_indexedFind fe n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INDEXED_BELOW] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_FIND;SOURCE_INDEXED_PUSH;SOURCE_INDEXED_OVERLAY;
    SOURCE_INDEXED_MAP;SOURCE_INDEXED_VISIBLE;SOURCE_INDEXED_BASE;find_const;LENGTH;ADD_CLAUSES] THEN
  ASM_CASES_TAC `ci_name ci=n` THEN ASM_REWRITE_TAC[ARITH_RULE `v<v+1`] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `a:num#constant_info` ASSUME_TAC)
    (ISPEC `source_indexedMap fe n` (cases "option")) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `a:num#constant_info`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `old:constant_info` SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `c<source_indexedVisible fe` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `c<v ==> c<v+1`]);;
let SOURCE_INDEXED_PUSH_READS = prove
 (`(!fe ci n.source_indexedRawTable(source_indexedPush fe ci)n=source_indexedRawTable fe n) /\
   (!fe tbl n.source_indexedFind(source_indexedPushTable fe tbl)n=source_indexedFind fe n) /\
   (!fe tbl n.source_indexedRawTable(source_indexedPushTable fe tbl)n=
      if source_tableStruct tbl=n then SOME tbl else source_indexedRawTable fe n) /\
   (!fe ci.source_indexedVisible(source_indexedPush fe ci)=source_indexedVisible fe+1) /\
   (!fe tbl.source_indexedVisible(source_indexedPushTable fe tbl)=source_indexedVisible fe)`,
  REWRITE_TAC[SOURCE_INDEXED_PUSH;SOURCE_INDEXED_PUSH_TABLE;SOURCE_INDEXED_RAW_TABLE;
    SOURCE_INDEXED_FIND;SOURCE_INDEXED_TABLES;SOURCE_INDEXED_BASE;SOURCE_INDEXED_OVERLAY;
    SOURCE_INDEXED_MAP;SOURCE_INDEXED_VISIBLE] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_INDEXED_PUSH_ALL_VISIBLE = prove
 (`!cs fe.source_indexedVisible(source_indexedPushAll cs fe)=source_indexedVisible fe+LENGTH cs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_INDEXED_PUSH_ALL;SOURCE_INDEXED_PUSH_READS;
    LENGTH;ADD_CLAUSES] THEN ARITH_TAC);;
let SOURCE_INDEXED_PUSH_TABLES_READS = prove
 (`!ts fe.source_indexedVisible(source_indexedPushTables ts fe)=source_indexedVisible fe /\
   (!n.source_indexedFind(source_indexedPushTables ts fe)n=source_indexedFind fe n)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_INDEXED_PUSH_TABLES;SOURCE_INDEXED_PUSH_READS]);;
let SOURCE_INDEXED_TWIN = new_definition
 `source_indexedTwin left right <=>
   (!n.source_indexedFind left n=source_indexedFind right n) /\
   (!n.source_indexedRawTable left n=source_indexedRawTable right n) /\
   source_indexedVisible left=source_indexedVisible right /\
   source_indexedBelow left /\ source_indexedBelow right`;;
let SOURCE_INDEXED_TWIN_TABLE = prove
 (`!left right.source_indexedTwin left right ==>
   (!n.source_indexedFindTable left n=source_indexedFindTable right n) /\
   (!n i.source_indexedFindProj left n i=source_indexedFindProj right n i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INDEXED_TWIN] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_FIND_TABLE;SOURCE_INDEXED_FIND_PROJ]);;
let SOURCE_INDEXED_TWIN_PUSH = prove
 (`!left right ci.source_indexedTwin left right ==>
   source_indexedTwin(source_indexedPush left ci)(source_indexedPush right ci)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INDEXED_TWIN] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_BELOW_FIND_PUSH;SOURCE_INDEXED_BELOW_PUSH;SOURCE_INDEXED_PUSH_READS]);;
let SOURCE_INDEXED_TWIN_PUSH_TABLE = prove
 (`!left right tbl.source_indexedTwin left right ==>
   source_indexedTwin(source_indexedPushTable left tbl)(source_indexedPushTable right tbl)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INDEXED_TWIN] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_BELOW_TABLE;SOURCE_INDEXED_PUSH_READS]);;
let SOURCE_INDEXED_TWIN_PUSHES = prove
 (`(!cs left right.source_indexedTwin left right ==>
    source_indexedTwin(source_indexedPushAll cs left)(source_indexedPushAll cs right)) /\
   (!ts left right.source_indexedTwin left right ==>
    source_indexedTwin(source_indexedPushTables ts left)(source_indexedPushTables ts right))`,
  CONJ_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_PUSH_ALL;SOURCE_INDEXED_PUSH_TABLES] THEN
  ASM_MESON_TAC[SOURCE_INDEXED_TWIN_PUSH;SOURCE_INDEXED_TWIN_PUSH_TABLE]);;
let SOURCE_INDEXED_WORKER_VIEW = new_definition
 `source_indexedWorkerView B slots v=SourceIndexedEnv source_fullEmpty(\n.NONE)v
   (SourceFrozenBase B slots v)[](\n.NONE)`;;
let SOURCE_INDEXED_WORKER_READS = prove
 (`!B slots v.
   source_indexedBelow(source_indexedWorkerView B slots v) /\
   source_indexedVisible(source_indexedWorkerView B slots v)=v /\
   (!n.source_indexedFind(source_indexedWorkerView B slots v)n=
    source_frozenBaseFind(SourceFrozenBase B slots v)n) /\
   (!n.source_indexedRawTable(source_indexedWorkerView B slots v)n=
    source_frozenBaseTable(SourceFrozenBase B slots v)n)`,
  REWRITE_TAC[SOURCE_INDEXED_WORKER_VIEW;SOURCE_INDEXED_BELOW;SOURCE_INDEXED_VISIBLE;
    SOURCE_INDEXED_FIND;SOURCE_INDEXED_RAW_TABLE;SOURCE_INDEXED_OVERLAY;SOURCE_INDEXED_MAP;
    SOURCE_INDEXED_BASE;SOURCE_INDEXED_TABLES;find_const;distinctness "option"]);;
let SOURCE_INDEXED_VIEW_AGREES = new_definition
 `source_indexedViewAgrees B slots fe <=>
   (!n.source_frozenBaseFind(SourceFrozenBase B slots(source_indexedVisible fe))n=source_indexedFind fe n) /\
   (!n.source_frozenBaseTable(SourceFrozenBase B slots(source_indexedVisible fe))n=source_indexedRawTable fe n)`;;
let SOURCE_INDEXED_WORKER_TWIN = prove
 (`!B slots fe.source_indexedBelow fe /\ source_indexedViewAgrees B slots fe ==>
   source_indexedTwin(source_indexedWorkerView B slots(source_indexedVisible fe))fe`,
  REWRITE_TAC[SOURCE_INDEXED_TWIN;SOURCE_INDEXED_WORKER_READS;SOURCE_INDEXED_VIEW_AGREES] THEN
  MESON_TAC[]);;
let SOURCE_INDEXED_VIEW_EMPTY = prove
 (`!B slots.source_indexedViewAgrees B slots(source_indexedMake source_fullEmpty)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INDEXED_VIEW_AGREES;SOURCE_INDEXED_MAKE;
    SOURCE_FULL_EMPTY;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES;SOURCE_INDEXED_VISIBLE;
    SOURCE_INDEXED_FIND;SOURCE_INDEXED_RAW_TABLE;SOURCE_INDEXED_MAP;SOURCE_INDEXED_TABLES;
    SOURCE_INDEXED_OVERLAY;SOURCE_INDEXED_BASE;SOURCE_INDEXED_EMPTY_BASE;SOURCE_INDEX_BUILD;
    SOURCE_INDEX_TABLE_BUILD;find_const;LENGTH;SOURCE_FROZEN_BASE_FIND;SOURCE_FROZEN_BASE_TABLE] THEN
  CONJ_TAC THEN GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `a:num#num#num` SUBST1_TAC)
    (ISPEC `B(n:kname):(num#num#num)option` (cases "option")) THEN
  REWRITE_TAC[] THEN MP_TAC(ISPEC `a:num#num#num`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `kj:num#num` SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `kj:num#num`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num`(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[LT]);;
let source_indexed_worker_twins_theorems=[
 "SOURCE_INDEXED_BELOW_EMPTY",SOURCE_INDEXED_BELOW_EMPTY;
 "SOURCE_INDEXED_BELOW_PUSH",SOURCE_INDEXED_BELOW_PUSH;
 "SOURCE_INDEXED_BELOW_TABLE",SOURCE_INDEXED_BELOW_TABLE;
 "SOURCE_INDEXED_BELOW_PUSHES",SOURCE_INDEXED_BELOW_PUSHES;
 "SOURCE_INDEXED_BELOW_FIND_PUSH",SOURCE_INDEXED_BELOW_FIND_PUSH;
 "SOURCE_INDEXED_PUSH_READS",SOURCE_INDEXED_PUSH_READS;
 "SOURCE_INDEXED_PUSH_ALL_VISIBLE",SOURCE_INDEXED_PUSH_ALL_VISIBLE;
 "SOURCE_INDEXED_PUSH_TABLES_READS",SOURCE_INDEXED_PUSH_TABLES_READS;
 "SOURCE_INDEXED_TWIN_TABLE",SOURCE_INDEXED_TWIN_TABLE;
 "SOURCE_INDEXED_TWIN_PUSH",SOURCE_INDEXED_TWIN_PUSH;
 "SOURCE_INDEXED_TWIN_PUSH_TABLE",SOURCE_INDEXED_TWIN_PUSH_TABLE;
 "SOURCE_INDEXED_TWIN_PUSHES",SOURCE_INDEXED_TWIN_PUSHES;
 "SOURCE_INDEXED_WORKER_READS",SOURCE_INDEXED_WORKER_READS;
 "SOURCE_INDEXED_WORKER_TWIN",SOURCE_INDEXED_WORKER_TWIN;
 "SOURCE_INDEXED_VIEW_EMPTY",SOURCE_INDEXED_VIEW_EMPTY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INDEXED WORKER TWINS VERIFIED] %s\n%!" name)source_indexed_worker_twins_theorems;;
