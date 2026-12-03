(* Exact indexed-reader congruence, including the returned memo state.
   These statements need only concrete constant lookup equality; they
   do not assume semantic validity, memo validity or a checker callback. *)
open Con_leche;;
open Source_indexed_env;;
open Source_indexed_literal_guards;;
open Source_cached_resolution_walk;;
open Source_cached_install_guards;;
open Source_cached_constant_reads;;
let SOURCE_INDEXED_LITERAL_CONGRUENCE = prove
 (`!left right.(!n.source_indexedFind left n=source_indexedFind right n) ==>
   source_indexedNatSupported left=source_indexedNatSupported right /\
   source_indexedStrSupported left=source_indexedStrSupported right /\
   (!e.source_indexedUnresolvedKind left e=source_indexedUnresolvedKind right e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_NAT_SUPPORTED;SOURCE_INDEXED_STR_SUPPORTED;
    SOURCE_INDEXED_UNRESOLVED_KIND]);;
let SOURCE_INDEXED_RESOLUTION_CONGRUENCE = prove
 (`!e left right.(!n.source_indexedFind left n=source_indexedFind right n) ==>
   source_indexedConstsResolve left e=source_indexedConstsResolve right e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_CONSTS_RESOLVE;SOURCE_INDEXED_RESOLVED;ALL_MEM]);;
let SOURCE_CACHED_RESOLUTION_CONGRUENCE = prove
 (`!left right exclusive key e.(!n.source_indexedFind left n=source_indexedFind right n) ==>
   source_cachedConstsResolve exclusive key left e=source_cachedConstsResolve exclusive key right e`,
  REWRITE_TAC[SOURCE_CACHED_CONSTS_RESOLVE_SPEC] THEN
  MESON_TAC[SOURCE_INDEXED_RESOLUTION_CONGRUENCE]);;
let SOURCE_CACHED_HEADER_CONGRUENCE = prove
 (`!left right exclusive key cv st.(!n.source_indexedFind left n=source_indexedFind right n) ==>
   source_cachedInstallHeader exclusive key left cv st=source_cachedInstallHeader exclusive key right cv st`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_cachedConstsResolve exclusive key left(cv_type cv)=
    source_cachedConstsResolve exclusive key right(cv_type cv) /\
   source_indexedUnresolvedKind left(cv_type cv)=source_indexedUnresolvedKind right(cv_type cv)`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_RESOLUTION_CONGRUENCE;SOURCE_INDEXED_LITERAL_CONGRUENCE];
    ASM_REWRITE_TAC[SOURCE_CACHED_INSTALL_HEADER]]);;
let SOURCE_CACHED_VALUE_CONGRUENCE = prove
 (`!left right exclusive key cv value st.(!n.source_indexedFind left n=source_indexedFind right n) ==>
   source_cachedInstallValue exclusive key left cv value st=source_cachedInstallValue exclusive key right cv value st`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_cachedConstsResolve exclusive key left value=
    source_cachedConstsResolve exclusive key right value /\
   source_indexedUnresolvedKind left value=source_indexedUnresolvedKind right value`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_RESOLUTION_CONGRUENCE;SOURCE_INDEXED_LITERAL_CONGRUENCE];
    ASM_REWRITE_TAC[SOURCE_CACHED_INSTALL_VALUE]]);;
let SOURCE_CACHED_GUARDS_CONGRUENCE = prove
 (`!left right exclusive key cv value st.(!n.source_indexedFind left n=source_indexedFind right n) ==>
   source_cachedInstallGuards exclusive key left cv value st=source_cachedInstallGuards exclusive key right cv value st`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(!next.source_cachedInstallHeader exclusive key left cv next=
    source_cachedInstallHeader exclusive key right cv next) /\
   (!next.source_cachedInstallValue exclusive key left cv value next=
    source_cachedInstallValue exclusive key right cv value next)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_HEADER_CONGRUENCE;SOURCE_CACHED_VALUE_CONGRUENCE];
    ASM_REWRITE_TAC[SOURCE_CACHED_INSTALL_GUARDS]]);;
let SOURCE_CACHED_STORED_READ_CONGRUENCE = prove
 (`!left right.(!n.source_indexedFind left n=source_indexedFind right n) ==>
   (!interned n us st.source_cachedTypeAt left interned n us st=source_cachedTypeAt right interned n us st) /\
   (!interned n us st.source_cachedValueAt left interned n us st=source_cachedValueAt right interned n us st) /\
   (!internedC internedJ c j us st.source_cachedRuleAt left internedC internedJ c j us st=
     source_cachedRuleAt right internedC internedJ c j us st)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_TYPE_AT;SOURCE_CACHED_VALUE_AT;SOURCE_CACHED_RULE_AT]);;
let source_cached_index_congruence_theorems=[
 "SOURCE_INDEXED_LITERAL_CONGRUENCE",SOURCE_INDEXED_LITERAL_CONGRUENCE;
 "SOURCE_INDEXED_RESOLUTION_CONGRUENCE",SOURCE_INDEXED_RESOLUTION_CONGRUENCE;
 "SOURCE_CACHED_RESOLUTION_CONGRUENCE",SOURCE_CACHED_RESOLUTION_CONGRUENCE;
 "SOURCE_CACHED_HEADER_CONGRUENCE",SOURCE_CACHED_HEADER_CONGRUENCE;
 "SOURCE_CACHED_VALUE_CONGRUENCE",SOURCE_CACHED_VALUE_CONGRUENCE;
 "SOURCE_CACHED_GUARDS_CONGRUENCE",SOURCE_CACHED_GUARDS_CONGRUENCE;
 "SOURCE_CACHED_STORED_READ_CONGRUENCE",SOURCE_CACHED_STORED_READ_CONGRUENCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED INDEX CONGRUENCE VERIFIED] %s\n%!" name)source_cached_index_congruence_theorems;;
