(* Uniform set bounds for recursive telescope supports.  The guard keeps
   bounds small without assuming that an arbitrary candidate carrier is
   itself small.  Disjoint tags retain which field produced an occurrence. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_universe;;
open Set_theory_types;;
open Set_theory_family;;
open Set_model_ops;;
open Source_recursive_fields;;
let SOURCE_GUARD_BOUND = new_definition
 `source_guardBound S w x = if source_smallAt S w x then x else st_empty S`;;
let SOURCE_GUARD_BOUND_EQ = prove
 (`!S w x. source_smallAt S w x ==> source_guardBound S w x=x`,
  SIMP_TAC[SOURCE_GUARD_BOUND]);;
let SOURCE_GUARD_BOUND_SMALL = prove
 (`!S w x. SetTheory S ==> source_smallAt S w(source_guardBound S w x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_GUARD_BOUND] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_SMALL_AT] THEN
  ASM_SIMP_TAC[st_mem;st_tg;ST_EMPTY_CORE;C_EMPTY_MEM_TG;GSYM SET_THEORY]);;
let SOURCE_SUPPORT_SUM = new_definition
 `source_supportSum S x y = c_union(st_core S)(c_pair(st_core S)
   (c_image(st_core S)(c_kpair(st_core S)(st_empty S))x)
   (c_image(st_core S)(c_kpair(st_core S)(c_unit(st_core S)))y))`;;
let SOURCE_SUPPORT_SUM_MEM = prove
 (`!S p x y. SetTheory S ==> (st_mem S p(source_supportSum S x y) <=>
   (?b. st_mem S b x /\ p=c_kpair(st_core S)(st_empty S)b) \/
   (?b. st_mem S b y /\ p=c_kpair(st_core S)(c_unit(st_core S))b))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_SUPPORT_SUM;st_mem;
    C_MEM_UNION;C_MEM_PAIR;C_MEM_IMAGE;GSYM SET_THEORY;EXISTS_OR_THM;RIGHT_OR_DISTRIB] THEN
  ASM_SIMP_TAC[UNWIND_THM2;C_MEM_IMAGE;GSYM SET_THEORY]);;
let SOURCE_SUPPORT_SUM_LEFT = prove
 (`!S x y b. SetTheory S /\ st_mem S b x ==>
   st_mem S(c_kpair(st_core S)(st_empty S)b)(source_supportSum S x y)`,
  SIMP_TAC[SOURCE_SUPPORT_SUM_MEM] THEN MESON_TAC[]);;
let SOURCE_SUPPORT_SUM_RIGHT = prove
 (`!S x y b. SetTheory S /\ st_mem S b y ==>
   st_mem S(c_kpair(st_core S)(c_unit(st_core S))b)(source_supportSum S x y)`,
  SIMP_TAC[SOURCE_SUPPORT_SUM_MEM] THEN MESON_TAC[]);;
let SOURCE_SUPPORT_SUM_SMALL = prove
 (`!S w x y. SetTheory S /\ source_smallAt S w x /\ source_smallAt S w y ==>
   source_smallAt S w(source_supportSum S x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SMALL_AT] THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `c_tg_universe(st_core S)(st_tg S w)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[st_tg;C_TG_POS;GSYM SET_THEORY];ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S(st_empty S)(st_tg S w) /\ st_mem S(c_unit(st_core S))(st_tg S w)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ST_EMPTY_CORE;st_mem;st_tg;C_EMPTY_MEM_TG;GSYM SET_THEORY] THEN
    REWRITE_TAC[c_unit] THEN MATCH_MP_TAC C_TG_SING_MEM THEN
    ASM_SIMP_TAC[GSYM SET_THEORY;GSYM st_tg;GSYM st_mem] THEN
    MP_TAC(SPECL[`S:st_ops`;`w:num`] SOURCE_SMALL_PT) THEN
    ASM_SIMP_TAC[SOURCE_SMALL_AT;st_pt];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_SUPPORT_SUM;st_mem] THEN MATCH_MP_TAC C_TG_UNION_MEM THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY] THEN MATCH_MP_TAC C_TG_PAIR_MEM THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY] THEN CONJ_TAC THEN
  MATCH_MP_TAC C_TG_IMAGE_MEM THEN ASM_SIMP_TAC[GSYM SET_THEORY;GSYM st_mem] THEN
  X_GEN_TAC `z:V` THEN DISCH_TAC THEN REWRITE_TAC[st_mem] THEN
  MATCH_MP_TAC C_TG_KPAIR_MEM THEN ASM_REWRITE_TAC[GSYM SET_THEORY;GSYM st_mem] THEN
  ASM_MESON_TAC[C_TG_TRANS;st_mem]);;
let SOURCE_SUPPORT_SUM_SUBSET = prove
 (`!S a b x y. SetTheory S /\ c_subset(st_core S)a x /\ c_subset(st_core S)b y ==>
   c_subset(st_core S)(source_supportSum S a b)(source_supportSum S x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c_subset;GSYM st_mem] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_SUPPORT_SUM_MEM] THEN ASM_MESON_TAC[]);;
let source_recursive_bounds_theorems = [
 "SOURCE_GUARD_BOUND_EQ",SOURCE_GUARD_BOUND_EQ;
 "SOURCE_GUARD_BOUND_SMALL",SOURCE_GUARD_BOUND_SMALL;
 "SOURCE_SUPPORT_SUM_MEM",SOURCE_SUPPORT_SUM_MEM;
 "SOURCE_SUPPORT_SUM_LEFT",SOURCE_SUPPORT_SUM_LEFT;
 "SOURCE_SUPPORT_SUM_RIGHT",SOURCE_SUPPORT_SUM_RIGHT;
 "SOURCE_SUPPORT_SUM_SMALL",SOURCE_SUPPORT_SUM_SMALL;
 "SOURCE_SUPPORT_SUM_SUBSET",SOURCE_SUPPORT_SUM_SUBSET];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE BOUNDS VERIFIED] %s\n%!" name)source_recursive_bounds_theorems;;
