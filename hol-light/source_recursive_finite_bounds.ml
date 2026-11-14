(* Finite unions of support bounds stay in the block universe. Neither
   the constructor family nor its bound is chosen from a candidate tuple. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_universe;;
open Set_theory_family;;
open Source_recursive_fields;;
let SOURCE_FINITE_BOUND = new_recursive_definition num_RECURSION
 `(!S f:num->V. source_finiteBound S 0 f=st_empty S) /\
  (!S n f:num->V. source_finiteBound S(SUC n)f=
    c_union(st_core S)(c_pair(st_core S)(f n)(source_finiteBound S n f)))`;;
let SOURCE_FINITE_BOUND_MEM = prove
 (`!n S f j. SetTheory S ==>
   (st_mem S j(source_finiteBound S n f) <=> ?i. i<n /\ st_mem S j(f i))`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[SOURCE_FINITE_BOUND;ST_NOT_MEM_EMPTY;LT];
    ASM_SIMP_TAC[SOURCE_FINITE_BOUND;st_mem;C_MEM_UNION;C_MEM_PAIR;GSYM SET_THEORY;
      EXISTS_OR_THM;RIGHT_OR_DISTRIB;UNWIND_THM2] THEN
    ASM_REWRITE_TAC[GSYM st_mem;LT] THEN ASM_MESON_TAC[]]);;
let SOURCE_FINITE_BOUND_CONTAINS = prove
 (`!S n f i. SetTheory S /\ i<n ==>
   c_subset(st_core S)(f i)(source_finiteBound S n f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_subset;GSYM st_mem] THEN
  X_GEN_TAC `j:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[SOURCE_FINITE_BOUND_MEM] THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]);;
let SOURCE_FINITE_BOUND_SMALL = prove
 (`!n S w f. SetTheory S /\ (!i. i<n ==> source_smallAt S w(f i)) ==>
   source_smallAt S w(source_finiteBound S n f)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[SOURCE_FINITE_BOUND;SOURCE_SMALL_AT;st_mem;ST_EMPTY_CORE;st_tg] THEN
    ASM_SIMP_TAC[ST_EMPTY_CORE;C_EMPTY_MEM_TG;GSYM SET_THEORY];
    SUBGOAL_THEN `source_smallAt S w(source_finiteBound S n f) /\ source_smallAt S w((f:num->V)n)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
      ASM_MESON_TAC[LT];ALL_TAC] THEN
    REWRITE_TAC[SOURCE_SMALL_AT] THEN DISCH_TAC THEN
    REWRITE_TAC[SOURCE_FINITE_BOUND;st_mem] THEN MATCH_MP_TAC C_TG_UNION_MEM THEN
    ASM_SIMP_TAC[GSYM SET_THEORY;st_tg;C_TG_POS] THEN MATCH_MP_TAC C_TG_PAIR_MEM THEN
    ASM_SIMP_TAC[GSYM SET_THEORY;st_tg;C_TG_POS;GSYM st_mem] THEN
    ASM_MESON_TAC[SOURCE_SMALL_AT;st_tg]]);;
let source_recursive_finite_bounds_theorems = [
 "SOURCE_FINITE_BOUND_MEM",SOURCE_FINITE_BOUND_MEM;
 "SOURCE_FINITE_BOUND_CONTAINS",SOURCE_FINITE_BOUND_CONTAINS;
 "SOURCE_FINITE_BOUND_SMALL",SOURCE_FINITE_BOUND_SMALL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE FINITE BOUNDS VERIFIED] %s\n%!" name)source_recursive_finite_bounds_theorems;;
