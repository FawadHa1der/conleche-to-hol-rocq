(* Uniform, empty-terminated pair towers. The same semantic projections used
   by the source checker recover every positive-level constructor field. *)
open Con_leche;;
open Set_theory_core;;
open Source_block_telescope;;
let SOURCE_MK_TOWER = new_recursive_definition list_RECURSION
 `(!S. source_mkTower S []=st_empty S) /\
  (!S x xs. source_mkTower S(CONS x xs)=st_opair S x(source_mkTower S xs))`;;
let SOURCE_TUP_W = new_definition
 `source_tupW S w xs=if w=0 then st_pt S else source_mkTower S xs`;;
let SOURCE_PROJ_LIST = new_recursive_definition num_RECURSION
 `(!S z. source_projList S 0 z=[]) /\
  (!S n z. source_projList S(SUC n)z=CONS(st_sfst S z)(source_projList S n(st_ssnd S z)))`;;
let SOURCE_OPAIR_NE_EMPTY = prove
 (`!S x y. SetTheory S ==> ~(st_opair S x y=st_empty S)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[ST_OPAIR_CORE;ST_EMPTY_CORE] THEN
  ASM_MESON_TAC[c_kpair;C_MEM_PAIR;C_NOT_MEM_EMPTY;SET_THEORY]);;
let SOURCE_OPAIR_INJECTIVE = prove
 (`!S x y x' y'. SetTheory S ==>
   (st_opair S x y=st_opair S x' y' <=> x=x' /\ y=y')`,
  REWRITE_TAC[ST_OPAIR_CORE] THEN MESON_TAC[C_KPAIR_INJ;SET_THEORY]);;
let SOURCE_PROJ_LIST_LENGTH = prove
 (`!n S z. LENGTH(source_projList S n z)=n`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_PROJ_LIST;LENGTH]);;
let SOURCE_PROJ_LIST_TOWER = prove
 (`!xs S. SetTheory S ==> source_projList S(LENGTH xs)(source_mkTower S xs)=xs`,
  LIST_INDUCT_TAC THEN ASM_SIMP_TAC[LENGTH;SOURCE_PROJ_LIST;SOURCE_MK_TOWER;ST_SFST_OPAIR;ST_SSND_OPAIR]);;
let SOURCE_PROJ_TOWER = prove
 (`!xs S i. SetTheory S /\ i<LENGTH xs ==> st_proj S i(source_mkTower S xs)=EL i xs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH;LT];
    GEN_TAC THEN INDUCT_TAC THEN
    ASM_SIMP_TAC[LENGTH;LT_SUC;SOURCE_MK_TOWER;st_proj;ST_SFST_OPAIR;ST_SSND_OPAIR;EL;HD;TL]]);;
let SOURCE_PROJ_TOWER_OPTION = prove
 (`!xs S i x. SetTheory S /\ source_nthOption xs i=SOME x ==> st_proj S i(source_mkTower S xs)=x`,
  REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[SOURCE_PROJ_TOWER]);;
let SOURCE_PROJ_LIST_POINT = prove
 (`!n S. SetTheory S ==> source_projList S n(st_pt S)=REPLICATE n(st_pt S)`,
  INDUCT_TAC THEN ASM_SIMP_TAC[SOURCE_PROJ_LIST;REPLICATE;ST_SFST_PT;ST_SSND_PT]);;
let SOURCE_TOWER_INJECTIVE = prove
 (`!xs ys S. SetTheory S /\ source_mkTower S xs=source_mkTower S ys ==> xs=ys`,
  LIST_INDUCT_TAC THENL
   [GEN_TAC THEN GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:V list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_MK_TOWER] THEN MESON_TAC[SOURCE_OPAIR_NE_EMPTY];
    REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:V list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_MK_TOWER] THENL
     [MESON_TAC[SOURCE_OPAIR_NE_EMPTY];
      ASM_MESON_TAC[SOURCE_OPAIR_INJECTIVE]]]);;
let source_tuple_values_theorems = [
 "SOURCE_OPAIR_NE_EMPTY",SOURCE_OPAIR_NE_EMPTY;
 "SOURCE_OPAIR_INJECTIVE",SOURCE_OPAIR_INJECTIVE;
 "SOURCE_PROJ_LIST_LENGTH",SOURCE_PROJ_LIST_LENGTH;
 "SOURCE_PROJ_LIST_TOWER",SOURCE_PROJ_LIST_TOWER;
 "SOURCE_PROJ_TOWER",SOURCE_PROJ_TOWER;
 "SOURCE_PROJ_TOWER_OPTION",SOURCE_PROJ_TOWER_OPTION;
 "SOURCE_PROJ_LIST_POINT",SOURCE_PROJ_LIST_POINT;
 "SOURCE_TOWER_INJECTIVE",SOURCE_TOWER_INJECTIVE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE TUPLE VALUES VERIFIED] %s\n%!" name)source_tuple_values_theorems;;
