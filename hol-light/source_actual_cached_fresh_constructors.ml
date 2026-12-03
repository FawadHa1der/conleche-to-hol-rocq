(* Constructor and pass freshness from literal accepted control paths.
   The proof observes names and index updates only; no semantic checker
   simulation or prefix scope is used to justify a push. *)
open Con_leche;;
open Source_actual_cached_fresh_formers;;
open Source_actual_cached_constructor;;
open Source_actual_cached_block_prefix;;
open Source_actual_cached_block_pass;;
open Source_actual_cached_tail_entry;;
open Source_actual_cached_former_install;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_indexed_env;;
open Source_indexed_push_chain;;
open Source_indexed_guarded_pushes;;
open Source_constructor_indices;;
open Source_ctor_checked_signatures;;
open Source_block_shape;;
open Source_block_pass_records;;
open Source_table_records;;
open Source_declaration_checks;;
let SOURCE_ACTUAL_CACHED_SUM_CTOR_FRESH = prove
 (`!fuel mode exclusive key fe0 fe t lps np ni s prop large cv nf cvTa st q next.
   source_actualCachedSumCtor fuel mode exclusive key fe0 fe t lps np ni s prop large cv nf cvTa st=
    INR(q,next) ==>
   FST q=cv /\ source_indexedFind fe(cv_name cv)=NONE`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_SUM_CTOR_TRACE] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_CONSTANT_FRESH;FST]);;
let SOURCE_ACTUAL_CACHED_SUM_CTORS_FRESH = prove
 (`!cs fuel mode exclusive key fe0 fe t lps np ni s prop large cvTa st q next.
   source_actualCachedSumCtors cs fuel mode exclusive key fe0 fe t lps np ni s prop large cvTa st=
    INR(q,next) ==>
   FST q=cs /\ ALL(\c.source_indexedFind fe(cv_name(FST c))=NONE)cs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_SUM_CTORS;SOURCE_CACHED_PURE_RUN] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[FST;ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_SUM_CTORS;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_PURE_RUN] THEN STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_SUM_CTOR_FRESH;ALL;FST;PAIR]);;
let SOURCE_ACTUAL_CACHED_BLOCK_CTORS_FRESH = prove
 (`!members fuel mode exclusive key fe0 fe p st q next.
   source_actualCachedBlockCtors members fuel mode exclusive key fe0 fe p st=INR(q,next) ==>
   FST q=MAP(\m.source_ms_ctors(FST m))members /\
   ALL(ALL(\c.source_indexedFind fe(cv_name(FST c))=NONE))(FST q)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_CTORS;SOURCE_CACHED_PURE_RUN] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[FST;MAP;ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_CTORS;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_PURE_RUN] THEN STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_SUM_CTORS_FRESH;MAP;ALL;FST]);;
let SOURCE_ACTUAL_CACHED_CTOR_PREFIX_FRESH = prove
 (`!fuel mode exclusive key before fe p isRec st fe1 cvs p1 ctors sorts next.
   source_indexedPushChain before fe /\ source_nameNodup(source_memberNames p) /\
   source_actualCachedBlockCtorPrefix fuel mode exclusive key fe p isRec st=
    INR((fe1,cvs,p1,ctors,sorts),next) ==>
   source_indexedPushChain before fe1 /\ source_bs_members p1=source_bs_members p /\
   ctors=MAP source_ms_ctors(source_bs_members p) /\
   ALL(ALL(\c.source_indexedFind fe1(cv_name(FST c))=NONE))ctors /\
   ALL(\ms.source_fullFind before(cv_name(source_ms_cvT ms))=NONE)(source_bs_members p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?afterInds.
   source_actualCachedBlockInds fuel mode exclusive key fe p isRec st=INR((fe1,cvs,p1),afterInds) /\
   source_actualCachedBlockCtors(source_zip(source_bs_members p1)cvs)fuel mode exclusive key fe1 fe1 p1
    (source_cachedFlushed afterInds)=INR((ctors,sorts),next)`
    (X_CHOOSE_THEN `afterInds:source_cached_state` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_CTOR_PREFIX;SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_FLUSH_RUN;SOURCE_CACHED_PURE_RUN;LET_DEF;LET_END_DEF;PAIR;FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_indexedPushChain before fe1 /\ source_bs_members p1=source_bs_members p /\
   MAP cv_name cvs=source_memberNames p /\
   ALL(\ms.source_fullFind before(cv_name(source_ms_cvT ms))=NONE)(source_bs_members p)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_INDS_FRESH];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_bs_members p1)=LENGTH cvs` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `LENGTH:kname list->num`
     (ASSUME `MAP cv_name cvs=source_memberNames p`)) THEN
    ASM_REWRITE_TAC[SOURCE_BLOCK_MEMBER_NAMES;LENGTH_MAP] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ctors=MAP(\m.source_ms_ctors(FST m))(source_zip(source_bs_members p1)cvs) /\
   ALL(ALL(\c.source_indexedFind fe1(cv_name(FST c))=NONE))ctors`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_CTORS_FRESH;FST];ALL_TAC] THEN
  SUBGOAL_THEN `MAP(\m.source_ms_ctors(FST m))(source_zip(source_bs_members p1)cvs)=
   MAP source_ms_ctors(source_bs_members p1)` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`source_bs_members p1`;`cvs:constant_val list`] SOURCE_ZIP_LEFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `MAP source_ms_ctors`) THEN
    REWRITE_TAC[MAP_MAP;o_DEF];ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_ACTUAL_CACHED_PASS_FRESH = prove
 (`!fuel mode exclusive key before fe p isRec st fe1 q next.
   source_indexedPushChain before fe /\ source_nameNodup(source_memberNames p) /\
   source_actualCachedBlockPass fuel mode exclusive key fe p isRec st=INR((fe1,q),next) ==>
   source_indexedPushChain before fe1 /\
   source_bs_members(source_passShape q)=source_bs_members p /\
   source_passCtors q=MAP source_ms_ctors(source_bs_members p) /\
   ALL(ALL(\c.source_indexedFind fe1(cv_name(FST c))=NONE))(source_passCtors q) /\
   ALL(\ms.source_fullFind before(cv_name(source_ms_cvT ms))=NONE)(source_bs_members p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_PASS;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_PURE_RUN;LET_DEF;LET_END_DEF] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CTOR_PREFIX_FRESH;
    SOURCE_PASS_SHAPE;SOURCE_PASS_CTORS;PAIR;FST;SND]);;
let SOURCE_INDEXED_PUSH_ALL_APPEND = prove
 (`!xs ys fe.source_indexedPushAll(APPEND xs ys)fe=
   source_indexedPushAll ys(source_indexedPushAll xs fe)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;SOURCE_INDEXED_PUSH_ALL]);;
let SOURCE_INDEXED_CTOR_PUSHES = prove
 (`(!cs np fe.source_indexedConsSumCtors cs np fe=
    source_indexedPushAll(MAP(\c.CICtor(FST c)np(SND c))cs)fe) /\
   (!css np fe.source_indexedConsBlockCtors css np fe=
    source_indexedPushAll(MAP(\c.CICtor(FST c)np(SND c))(source_flat css))fe)`,
  SUBGOAL_THEN `!cs np fe.source_indexedConsSumCtors cs np fe=
   source_indexedPushAll(MAP(\c.CICtor(FST c)np(SND c))cs)fe` ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_INDEXED_CONS_SUM_CTORS;
     SOURCE_INDEXED_PUSH_ALL;MAP];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_CONS_BLOCK_CTORS;SOURCE_INDEXED_PUSH_ALL;
    SOURCE_FLAT;MAP;MAP_APPEND;SOURCE_INDEXED_PUSH_ALL_APPEND]);;
let SOURCE_ACTUAL_CACHED_PASS_CTOR_PUSHES_FRESH = prove
 (`!fuel mode exclusive key before fe p isRec st fe1 q next.
   source_indexedPushChain before fe /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c.cv_name(FST c))(source_allCtors p)) /\
   source_actualCachedBlockPass fuel mode exclusive key fe p isRec st=INR((fe1,q),next) ==>
   source_indexedPushChain before
    (source_indexedConsBlockCtors(source_passCtors q)(source_bs_nP(source_passShape q))fe1) /\
   ALL(\ms.source_fullFind before(cv_name(source_ms_cvT ms))=NONE)
    (source_bs_members(source_passShape q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedPushChain before fe1 /\
   source_bs_members(source_passShape q)=source_bs_members p /\
   source_passCtors q=MAP source_ms_ctors(source_bs_members p) /\
   ALL(ALL(\c.source_indexedFind fe1(cv_name(FST c))=NONE))(source_passCtors q) /\
   ALL(\ms.source_fullFind before(cv_name(source_ms_cvT ms))=NONE)(source_bs_members p)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_PASS_FRESH];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SOURCE_INDEXED_CTOR_PUSHES] THEN
  MATCH_MP_TAC SOURCE_INDEXED_CHAIN_PUSH_ALL THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_INDEXED_FRESH_NAMES;MAP_MAP;o_DEF;ci_name;toConstantVal] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_ALL_CTORS];
    ASM_MESON_TAC[SOURCE_INDEXED_CHAIN_FIND;SOURCE_FLAT_ALL;ALL_MAP;o_DEF;ALL_MEM]]);;
let source_actual_cached_fresh_constructors_theorems=[
 "SOURCE_ACTUAL_CACHED_SUM_CTOR_FRESH",SOURCE_ACTUAL_CACHED_SUM_CTOR_FRESH;
 "SOURCE_ACTUAL_CACHED_SUM_CTORS_FRESH",SOURCE_ACTUAL_CACHED_SUM_CTORS_FRESH;
 "SOURCE_ACTUAL_CACHED_BLOCK_CTORS_FRESH",SOURCE_ACTUAL_CACHED_BLOCK_CTORS_FRESH;
 "SOURCE_ACTUAL_CACHED_CTOR_PREFIX_FRESH",SOURCE_ACTUAL_CACHED_CTOR_PREFIX_FRESH;
 "SOURCE_ACTUAL_CACHED_PASS_FRESH",SOURCE_ACTUAL_CACHED_PASS_FRESH;
 "SOURCE_INDEXED_PUSH_ALL_APPEND",SOURCE_INDEXED_PUSH_ALL_APPEND;
 "SOURCE_INDEXED_CTOR_PUSHES",SOURCE_INDEXED_CTOR_PUSHES;
 "SOURCE_ACTUAL_CACHED_PASS_CTOR_PUSHES_FRESH",SOURCE_ACTUAL_CACHED_PASS_CTOR_PUSHES_FRESH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED FRESH CONSTRUCTORS VERIFIED] %s\n%!" name)source_actual_cached_fresh_constructors_theorems;;
