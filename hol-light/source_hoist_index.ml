(* First-occurrence name index for the source ground-hoist pass. *)
open Con_leche;;
open Source_prepare_front;;
open Source_used_constants;;
open Source_nest_context;;
let SOURCE_INDEX_GET = new_recursive_definition list_RECURSION
 `(!n. source_indexGet [] n=NONE) /\
  (!p rest n. source_indexGet(CONS p rest)n=if FST p=n then SOME(SND p) else source_indexGet rest n)`;;
let SOURCE_INDEX_ADD = new_definition
 `source_indexAdd idx (n:kname)(i:num)=if source_indexGet idx n=NONE then CONS(n,i)idx else idx`;;
let SOURCE_INDEX_NAMES = new_recursive_definition list_RECURSION
 `(!idx i. source_indexNames [] i idx=idx) /\
  (!n ns i idx. source_indexNames(CONS n ns)i idx=source_indexNames ns i(source_indexAdd idx n i))`;;
let SOURCE_INDEX_BUILD_FROM = new_recursive_definition list_RECURSION
 `(!i idx. source_hoistIndexBuildFrom [] i idx=idx) /\
  (!d ds i idx. source_hoistIndexBuildFrom(CONS d ds)i idx=source_hoistIndexBuildFrom ds(SUC i)(source_indexNames(source_declNames d)i idx))`;;
let SOURCE_INDEX_BUILD = new_definition `source_hoistIndexBuild ds=source_hoistIndexBuildFrom ds 0 []`;;
let SOURCE_INDEX_REFERENCED = new_recursive_definition list_RECURSION
 `(!idx. source_indexReferenced [] idx=[]) /\
  (!n ns idx. source_indexReferenced(CONS n ns)idx=match source_indexGet idx n with
   NONE -> source_indexReferenced ns idx | SOME i -> CONS i(source_indexReferenced ns idx))`;;
let SOURCE_HOIST_EDGES = new_definition
 `source_hoistEdges ds i k=FILTER(\j. i<j /\ ~(j=k))
   (source_indexReferenced(source_usedConsts(source_getDefault ds k(DeclBasis BasisFalse)))(source_hoistIndexBuild ds))`;;
let SOURCE_INDEX_BOUNDED = new_definition
 `source_indexBounded size idx <=> !n i. source_indexGet idx n=SOME i ==> i<size`;;
let SOURCE_INDEX_ADD_KEEPS = prove
 (`!idx n i key old. source_indexGet idx key=SOME old ==>
   source_indexGet(source_indexAdd idx n i)key=SOME old`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_INDEX_ADD] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEX_GET;FST;SND] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[distinctness "option"]);;
let SOURCE_INDEX_NAMES_KEEP = prove
 (`!ns idx i key old. source_indexGet idx key=SOME old ==>
   source_indexGet(source_indexNames ns i idx)key=SOME old`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_INDEX_NAMES] THEN ASM_MESON_TAC[SOURCE_INDEX_ADD_KEEPS]);;
let SOURCE_INDEX_BUILD_KEEPS = prove
 (`!ds idx i key old. source_indexGet idx key=SOME old ==>
   source_indexGet(source_hoistIndexBuildFrom ds i idx)key=SOME old`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_INDEX_BUILD_FROM] THEN ASM_MESON_TAC[SOURCE_INDEX_NAMES_KEEP]);;
let SOURCE_INDEX_ADD_VALUE = prove
 (`!idx n i. source_indexGet(source_indexAdd idx n i)n=
   if source_indexGet idx n=NONE then SOME i else source_indexGet idx n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INDEX_ADD] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_INDEX_GET;FST;SND]);;
let SOURCE_INDEX_ADD_BOUND = prove
 (`!size idx n i. source_indexBounded size idx /\ i<size ==> source_indexBounded size(source_indexAdd idx n i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INDEX_BOUNDED] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_INDEX_ADD] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_INDEX_GET;FST;SND] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_INDEX_NAMES_BOUND = prove
 (`!ns size idx i. source_indexBounded size idx /\ i<size ==> source_indexBounded size(source_indexNames ns i idx)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_INDEX_NAMES] THEN ASM_MESON_TAC[SOURCE_INDEX_ADD_BOUND]);;
let SOURCE_INDEX_REFERENCED_BOUND = prove
 (`!ns (idx:(kname#num)list) size. source_indexBounded size idx ==> ALL(\i. i<size)(source_indexReferenced ns idx)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_INDEX_REFERENCED;ALL] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `source_indexGet (idx:(kname#num)list) h`(cases "option")) THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC(X_CHOOSE_THEN `i:num` ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[ALL] THEN ASM_MESON_TAC[SOURCE_INDEX_BOUNDED]);;
let SOURCE_INDEX_BUILD_BOUND = prove
 (`!ds i size idx. source_indexBounded size idx /\ i+LENGTH ds<=size ==>
   source_indexBounded size(source_hoistIndexBuildFrom ds i idx)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_INDEX_BUILD_FROM] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INDEX_BUILD_FROM;LENGTH] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_INDEX_NAMES_BOUND THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `i+SUC(LENGTH(t:kdeclaration list))<=size` THEN REWRITE_TAC[ADD_CLAUSES;LE_SUC_LT] THEN MESON_TAC[LE_ADD;LET_TRANS];
      ASM_MESON_TAC[ADD_CLAUSES]]]);;
let SOURCE_INDEX_BUILD_BOUNDED = prove
 (`!ds. source_indexBounded(LENGTH ds)(source_hoistIndexBuild ds)`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_INDEX_BUILD] THEN MATCH_MP_TAC SOURCE_INDEX_BUILD_BOUND THEN
  REWRITE_TAC[SOURCE_INDEX_BOUNDED;SOURCE_INDEX_GET;distinctness "option";ADD_CLAUSES;LE_REFL]);;
let SOURCE_HOIST_EDGES_BOUND = prove
 (`!ds i k. ALL(\j. j<LENGTH ds)(source_hoistEdges ds i k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_HOIST_EDGES;GSYM ALL_MEM;MEM_FILTER] THEN
  MP_TAC(SPECL[`source_usedConsts(source_getDefault ds k(DeclBasis BasisFalse))`;`source_hoistIndexBuild ds`;`LENGTH(ds:kdeclaration list)`]SOURCE_INDEX_REFERENCED_BOUND) THEN
  REWRITE_TAC[SOURCE_INDEX_BUILD_BOUNDED;GSYM ALL_MEM] THEN MESON_TAC[]);;
let source_hoist_index_theorems = [
 "SOURCE_INDEX_ADD_KEEPS",SOURCE_INDEX_ADD_KEEPS;
 "SOURCE_INDEX_NAMES_KEEP",SOURCE_INDEX_NAMES_KEEP;
 "SOURCE_INDEX_BUILD_KEEPS",SOURCE_INDEX_BUILD_KEEPS;
 "SOURCE_INDEX_ADD_VALUE",SOURCE_INDEX_ADD_VALUE;
 "SOURCE_INDEX_ADD_BOUND",SOURCE_INDEX_ADD_BOUND;
 "SOURCE_INDEX_NAMES_BOUND",SOURCE_INDEX_NAMES_BOUND;
 "SOURCE_INDEX_REFERENCED_BOUND",SOURCE_INDEX_REFERENCED_BOUND;
 "SOURCE_INDEX_BUILD_BOUND",SOURCE_INDEX_BUILD_BOUND;
 "SOURCE_INDEX_BUILD_BOUNDED",SOURCE_INDEX_BUILD_BOUNDED;
 "SOURCE_HOIST_EDGES_BOUND",SOURCE_HOIST_EDGES_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOIST INDEX VERIFIED] %s\n%!" name)source_hoist_index_theorems;;
