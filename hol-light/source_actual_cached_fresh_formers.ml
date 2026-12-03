(* Operational fresh-name evidence, independent of cache validity,
   environment models, recursive simulation and fuel witnesses. The
   actual header guard supplies freshness before any core call; a
   normalised former keeps its original name. *)
open Con_leche;;
open Source_actual_cached_decl_common;;
open Source_actual_cached_block_former;;
open Source_actual_cached_former_batch;;
open Source_actual_cached_former_install;;
open Source_cached_calls;;
open Source_cached_install_guards;;
open Source_cached_inference_operations;;
open Source_indexed_env;;
open Source_indexed_push_chain;;
open Source_indexed_guarded_pushes;;
open Source_table_records;;
open Source_block_shape;;
open Source_block_metadata;;
open Source_declaration_checks;;
open Source_inference;;
open Source_lambda;;
let SOURCE_CACHED_HEADER_FRESH = prove
 (`!exclusive key fe cv st unit next.
   source_cachedInstallHeader exclusive key fe cv st=INR(unit,next) ==>
   source_indexedFind fe(cv_name cv)=NONE`,
  REWRITE_TAC[SOURCE_CACHED_INSTALL_HEADER;SOURCE_CACHED_LIFT_RUN;
    SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN] THEN MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_CONSTANT_FRESH = prove
 (`!fuel mode exclusive key fe cv st unit next.
   source_actualCachedCheckConstant fuel mode exclusive key fe cv st=INR(unit,next) ==>
   source_indexedFind fe(cv_name cv)=NONE`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_CONSTANT;SOURCE_CACHED_BIND_RUN] THEN
  MESON_TAC[SOURCE_CACHED_HEADER_FRESH]);;
let SOURCE_ACTUAL_CACHED_SUM_TELE_NAME = prove
 (`!fuel mode exclusive key fe cv n st q next.
   source_actualCachedSumTele fuel mode exclusive key fe cv n cv st=INR(q,next) ==>
   cv_name(FST q)=cv_name cv`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_SUM_TELE_TRACE;
    SOURCE_ACTUAL_CACHED_SUM_TELE_NORMALIZE;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_PURE_RUN;LET_DEF;LET_END_DEF] THEN MESON_TAC[FST;cv_name]);;
let SOURCE_ACTUAL_CACHED_BLOCK_TELE_FRESH = prove
 (`!fuel mode exclusive key fe np ms st q next.
   source_actualCachedBlockTele fuel mode exclusive key fe np ms st=INR(q,next) ==>
   cv_name(FST q)=cv_name(source_ms_cvT ms) /\
   source_indexedFind fe(cv_name(source_ms_cvT ms))=NONE`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TELE;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_LIFT_RUN] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_CONSTANT_FRESH;SOURCE_ACTUAL_CACHED_SUM_TELE_NAME]);;
let SOURCE_ACTUAL_CACHED_BLOCK_TELES_FRESH = prove
 (`!members fuel mode exclusive key fe np st qs next.
   source_actualCachedBlockTeles members fuel mode exclusive key fe np st=INR(qs,next) ==>
   MAP(\q.cv_name(FST q))qs=MAP(\ms.cv_name(source_ms_cvT ms))members /\
   ALL(\ms.source_indexedFind fe(cv_name(source_ms_cvT ms))=NONE)members`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TELES;SOURCE_CACHED_PURE_RUN] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[MAP;ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TELES;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_PURE_RUN] THEN STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TELE_FRESH;MAP;ALL]);;
let SOURCE_INDEXED_CONS_BLOCK_INDS_FRESH = prove
 (`!cvs p isRec i before fe.
   source_indexedPushChain before fe /\
   source_indexedFreshNames(source_indexedEnv fe)(MAP cv_name cvs) ==>
   source_indexedPushChain before(source_indexedConsBlockInds cvs p isRec i fe)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_INDEXED_CONS_BLOCK_INDS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_INDEXED_CONS_BLOCK_INDS] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_INDEXED_CHAIN_PUSH THEN
    ASM_MESON_TAC[SOURCE_INDEXED_FRESH_NAMES;MAP;ALL;SOURCE_INDEXED_CHAIN_FIND;ci_name;toConstantVal];
    REWRITE_TAC[SOURCE_INDEXED_PUSH;SOURCE_INDEXED_ENV] THEN
    MP_TAC(SPECL[`source_indexedEnv fe`;`CIIndAll h(source_blockCapsAt p i isRec)`;
      `MAP cv_name t`] SOURCE_INDEXED_FRESH_NAMES_STEP) THEN
    ASM_REWRITE_TAC[ci_name;toConstantVal;GSYM MAP]]);;
let SOURCE_ACTUAL_CACHED_BLOCK_INDS_DATA = prove
 (`!fuel mode exclusive key fe p isRec st out cvs p1 next.
   source_actualCachedBlockInds fuel mode exclusive key fe p isRec st=INR((out,cvs,p1),next) ==>
   (?s.p1=source_blockWithSort p s) /\
   out=source_indexedConsBlockInds cvs p1 isRec 0 fe /\
   MAP cv_name cvs=source_memberNames p /\
   ALL(\ms.source_indexedFind fe(cv_name(source_ms_cvT ms))=NONE)(source_bs_members p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_INDS] THEN
  STRUCT_CASES_TAC(ISPEC `source_bs_members p`(cases "list")) THEN
  REWRITE_TAC[SOURCE_CACHED_THROW_NO_RUN;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_PURE_RUN;LET_DEF;LET_END_DEF;PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TELE_FRESH;SOURCE_ACTUAL_CACHED_BLOCK_TELES_FRESH;
    SOURCE_BLOCK_MEMBER_NAMES;MAP;MAP_MAP;o_DEF;ALL;FST;SND]);;
let SOURCE_ACTUAL_CACHED_BLOCK_INDS_FRESH = prove
 (`!fuel mode exclusive key before fe p isRec st out cvs p1 next.
   source_indexedPushChain before fe /\ source_nameNodup(source_memberNames p) /\
   source_actualCachedBlockInds fuel mode exclusive key fe p isRec st=INR((out,cvs,p1),next) ==>
   source_indexedPushChain before out /\ source_bs_members p1=source_bs_members p /\
   MAP cv_name cvs=source_memberNames p /\
   ALL(\ms.source_fullFind before(cv_name(source_ms_cvT ms))=NONE)(source_bs_members p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(?s.p1=source_blockWithSort p s) /\
   out=source_indexedConsBlockInds cvs p1 isRec 0 fe /\
   MAP cv_name cvs=source_memberNames p /\
   ALL(\ms.source_indexedFind fe(cv_name(source_ms_cvT ms))=NONE)(source_bs_members p)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_INDS_DATA];ALL_TAC] THEN
  SUBGOAL_THEN `source_indexedFreshNames(source_indexedEnv fe)(MAP cv_name cvs)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_INDEXED_FRESH_NAMES;SOURCE_BLOCK_MEMBER_NAMES;ALL_MAP;o_DEF] THEN
    ASM_MESON_TAC[SOURCE_INDEXED_CHAIN_FIND;ALL_MEM];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_INDEXED_CONS_BLOCK_INDS_FRESH;SOURCE_BLOCK_WITH_SORT;
    SOURCE_BS_MEMBERS;SOURCE_INDEXED_CHAIN_FIND_NONE;ALL_MEM]);;
let source_actual_cached_fresh_formers_theorems=[
 "SOURCE_CACHED_HEADER_FRESH",SOURCE_CACHED_HEADER_FRESH;
 "SOURCE_ACTUAL_CACHED_CONSTANT_FRESH",SOURCE_ACTUAL_CACHED_CONSTANT_FRESH;
 "SOURCE_ACTUAL_CACHED_SUM_TELE_NAME",SOURCE_ACTUAL_CACHED_SUM_TELE_NAME;
 "SOURCE_ACTUAL_CACHED_BLOCK_TELE_FRESH",SOURCE_ACTUAL_CACHED_BLOCK_TELE_FRESH;
 "SOURCE_ACTUAL_CACHED_BLOCK_TELES_FRESH",SOURCE_ACTUAL_CACHED_BLOCK_TELES_FRESH;
 "SOURCE_INDEXED_CONS_BLOCK_INDS_FRESH",SOURCE_INDEXED_CONS_BLOCK_INDS_FRESH;
 "SOURCE_ACTUAL_CACHED_BLOCK_INDS_DATA",SOURCE_ACTUAL_CACHED_BLOCK_INDS_DATA;
 "SOURCE_ACTUAL_CACHED_BLOCK_INDS_FRESH",SOURCE_ACTUAL_CACHED_BLOCK_INDS_FRESH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED FRESH FORMERS VERIFIED] %s\n%!" name)source_actual_cached_fresh_formers_theorems;;
