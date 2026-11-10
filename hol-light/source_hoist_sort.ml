(* Source keys, unique sorted index order, and the exact moved-name receipt. *)
open Con_leche;;
open Source_nest_context;;
open Source_prepare_front;;
open Source_hoist_walk;;
open Source_hoist_keys;;
open Source_sort_merge;;
open Source_sort_split;;
open Source_sort_unique;;
open Source_sort_shape;;
let SOURCE_H_SORTED_KEYS = new_definition
 `source_hSortedKeys target size=source_mergeSort source_hKeyLe(MAP(source_hKey target)(list_of_seq I size))`;;
let SOURCE_H_ORDER = new_definition
 `source_hOrder target size=MAP source_hKeyPos(source_hSortedKeys target size)`;;
let SOURCE_H_KEY_MAP = prove
 (`!xs target. MAP source_hKeyPos(MAP(source_hKey target)xs)=xs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP;SOURCE_H_KEY_POSITION]);;
let SOURCE_H_SORTED_KEYS_CORRECT = prove
 (`!target size. source_sorted source_hKeyLe(source_hSortedKeys target size) /\
   source_sameCounts(source_hSortedKeys target size)(MAP(source_hKey target)(list_of_seq I size))`,
  REWRITE_TAC[SOURCE_H_SORTED_KEYS;SOURCE_SAME_COUNTS] THEN
  MESON_TAC[SOURCE_MERGE_SORT_CORRECT;SOURCE_H_KEY_TRANS;SOURCE_H_KEY_TOTAL]);;
let SOURCE_H_SORTED_KEYS_UNIQUE = prove
 (`!target size ys. source_sorted source_hKeyLe ys /\ source_sameCounts ys(MAP(source_hKey target)(list_of_seq I size)) ==>
   source_hSortedKeys target size=ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_SORTED_UNIQUE THEN EXISTS_TAC `source_hKeyLe` THEN
  MP_TAC(SPECL[`target:(num option)list`;`size:num`]SOURCE_H_SORTED_KEYS_CORRECT) THEN
  ASM_REWRITE_TAC[SOURCE_H_KEY_REFL;SOURCE_H_KEY_ANTISYM;SOURCE_SAME_COUNTS] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_SAME_COUNTS]) THEN ASM_MESON_TAC[]);;
let SOURCE_H_ORDER_MAP_COUNT = prove
 (`!target size (f:num->A) d. source_declCount d(MAP f(source_hOrder target size))=source_declCount d(MAP f(list_of_seq I size))`,
  REWRITE_TAC[SOURCE_H_ORDER;SOURCE_H_SORTED_KEYS;GSYM MAP_o] THEN
  REWRITE_TAC[SOURCE_SORT_MAP_COUNT] THEN REWRITE_TAC[MAP_o;SOURCE_H_KEY_MAP]);;
let SOURCE_H_ORDER_LENGTH = prove
 (`!target size. LENGTH(source_hOrder target size)=size`,
  REWRITE_TAC[SOURCE_H_ORDER;SOURCE_H_SORTED_KEYS;LENGTH_MAP;SOURCE_SORT_LENGTH;LENGTH_LIST_OF_SEQ]);;
let SOURCE_ENUMERATE_RECORDS = prove
 (`!ds:A list default. MAP(\k. source_getDefault ds k default)(list_of_seq I(LENGTH ds))=ds`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LIST_EQ;LENGTH_MAP;LENGTH_LIST_OF_SEQ] THEN
  SIMP_TAC[EL_MAP;EL_LIST_OF_SEQ;LENGTH_LIST_OF_SEQ;I_THM;SOURCE_GET_DEFAULT]);;
let SOURCE_H_FLATTEN = new_recursive_definition list_RECURSION
 `(source_hFlatten []=[]) /\ (!xs rest. source_hFlatten(CONS xs rest)=APPEND xs(source_hFlatten rest))`;;
let SOURCE_H_APPLY = new_definition
 `source_hApply ds target=
  (MAP(\k. source_getDefault ds k(DeclBasis BasisFalse))(source_hOrder target(LENGTH ds)),
   source_hFlatten(MAP(\k. source_declNames(source_getDefault ds k(DeclBasis BasisFalse)))
     (FILTER(\k. ~(source_hAt target k=NONE))(list_of_seq I(LENGTH ds)))))`;;
let SOURCE_H_APPLY_COUNT = prove
 (`!ds target d. source_declCount d(FST(source_hApply ds target))=source_declCount d ds`,
  REWRITE_TAC[SOURCE_H_APPLY;FST;SOURCE_H_ORDER_MAP_COUNT;SOURCE_ENUMERATE_RECORDS]);;
let SOURCE_H_APPLY_LENGTH = prove
 (`!ds target. LENGTH(FST(source_hApply ds target))=LENGTH ds`,
  REWRITE_TAC[SOURCE_H_APPLY;FST;LENGTH_MAP;SOURCE_H_ORDER_LENGTH]);;
let SOURCE_H_APPLY_RECEIPT = prove
 (`!ds target. SND(source_hApply ds target)=source_hFlatten(MAP(\k. source_declNames(source_getDefault ds k(DeclBasis BasisFalse)))
   (FILTER(\k. ~(source_hAt target k=NONE))(list_of_seq I(LENGTH ds))))`,
  REWRITE_TAC[SOURCE_H_APPLY;SND]);;
let source_hoist_sort_theorems = [
 "SOURCE_H_KEY_MAP",SOURCE_H_KEY_MAP;
 "SOURCE_H_SORTED_KEYS_CORRECT",SOURCE_H_SORTED_KEYS_CORRECT;
 "SOURCE_H_SORTED_KEYS_UNIQUE",SOURCE_H_SORTED_KEYS_UNIQUE;
 "SOURCE_H_ORDER_MAP_COUNT",SOURCE_H_ORDER_MAP_COUNT;
 "SOURCE_H_ORDER_LENGTH",SOURCE_H_ORDER_LENGTH;
 "SOURCE_ENUMERATE_RECORDS",SOURCE_ENUMERATE_RECORDS;
 "SOURCE_H_APPLY_COUNT",SOURCE_H_APPLY_COUNT;
 "SOURCE_H_APPLY_LENGTH",SOURCE_H_APPLY_LENGTH;
 "SOURCE_H_APPLY_RECEIPT",SOURCE_H_APPLY_RECEIPT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOIST SORT VERIFIED] %s\n%!" name)source_hoist_sort_theorems;;
