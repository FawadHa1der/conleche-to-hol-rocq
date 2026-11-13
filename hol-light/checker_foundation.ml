(* Checker interface constructed from the replacement core.
   This removes the old contradictory axiom bundle; it does not by itself
   establish fidelity of the remaining checker/parser/machine definitions. *)
open Set_theory_core;;
open Set_theory_universe;;
open Set_theory_types;;
open Set_model_ops;;

new_type ("V", 0);;

let imax_nat = new_definition
  `imax_nat m n = if n = 0 then 0 else MAX m n`;;

let IMAX_NAT_ZERO_RIGHT = prove
 (`!m. imax_nat m 0 = 0`,
  GEN_TAC THEN REWRITE_TAC[imax_nat]);;

let IMAX_NAT_SUCC_RIGHT = prove
 (`!m k. imax_nat m (SUC k) = MAX m (SUC k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[imax_nat; NOT_SUC]);;

let LE_MAX_BOUND = prove
 (`!m n. m <= MAX m n /\ n <= MAX m n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN
  ASM_MESON_TAC[LE_CASES; LE_REFL]);;

(* A checker configuration contains only the primitive upstream core.
   No derived law or arbitrary projection operation is a record field. *)
let st_ops_INDUCT, st_ops_RECURSION = define_type "st_ops = ST_ops (V set_core)";;
let st_core = new_recursive_definition st_ops_RECURSION `st_core (ST_ops C) = C`;;
let st_mem = new_definition `st_mem S = c_mem (st_core S)`;;
let st_pt = new_definition `st_pt S = c_pt (st_core S)`;;
let st_univ = new_definition `st_univ S = c_tyU (st_core S)`;;
let st_tg = new_definition `st_tg S = c_tg (st_core S)`;;
let st_sep = new_definition `st_sep S = c_sep (st_core S)`;;
let st_upair = new_definition `st_upair S = c_pair (st_core S)`;;
let st_sUnion = new_definition `st_sUnion S = c_union (st_core S)`;;
let st_pow = new_definition `st_pow S = c_power (st_core S)`;;

let st_sfst = new_definition
 `st_sfst S p = if (?a b. p = c_kpair (st_core S) a b)
   then (@a. ?b. p = c_kpair (st_core S) a b) else st_pt S`;;
let st_ssnd = new_definition
 `st_ssnd S p = if (?a b. p = c_kpair (st_core S) a b)
   then (@b. p = c_kpair (st_core S) (st_sfst S p) b) else st_pt S`;;
let st_proj = new_recursive_definition num_RECURSION
 `(st_proj S 0 p = st_sfst S p) /\
  (!n p. st_proj S (SUC n) p = st_proj S n (st_ssnd S p))`;;
let st_field = new_recursive_definition num_RECURSION
 `(st_field S 0 p = st_sfst S p) /\
  (!n p. st_field S (SUC n) p = st_field S n (st_ssnd S p))`;;

(* Derived set operations over st_ops *)
let st_Sub = new_definition
  `st_Sub S A B <=> (!z. st_mem S z A ==> st_mem S z B)`;;

let st_bUnion = new_definition
  `st_bUnion S A B = st_sUnion S (st_upair S A B)`;;

let st_iteV = new_definition
  `st_iteV S (P:bool) X Y =
     st_bUnion S (st_sep S X (\z. P)) (st_sep S Y (\z. ~P))`;;

let st_unitSet = new_definition
  `st_unitSet S = st_upair S (st_pt S) (st_pt S)`;;

let st_truthVal = new_definition
  `st_truthVal S (P:bool) = st_sep S (st_unitSet S) (\x. P)`;;

let st_empty = new_definition
  `st_empty S = st_truthVal S F`;;

let st_eqv = new_definition
  `st_eqv S (a:V) (b:V) = st_truthVal S (a = b)`;;

let st_Strict = new_definition
 `st_Strict S A <=> ~(st_pt S = A) /\ ~(st_mem S (st_pt S) A)`;;

let st_Strict1 = new_definition
  `st_Strict1 S A <=> ~(A = st_pt S) /\ ~(st_mem S (st_pt S) A)`;;

let st_IsTy = new_definition
  `st_IsTy S A <=> ~(A = st_pt S) /\
     ((st_mem S A (st_univ S 0) /\ (!x. st_mem S x A ==> x = st_pt S)) \/
      st_Strict1 S A)`;;

let st_typeU = new_definition `st_typeU S n = st_univ S n`;;

(* Ordered pairs, dependent products, function graphs, and application *)
let st_opair = new_definition
  `st_opair S a b = st_upair S (st_upair S a a) (st_upair S a b)`;;

let st_piSet = new_definition
 `st_piSet S A B = (@p. !g. st_mem S g p <=>
   ?f. (!z. st_mem S z g <=> ?x. st_mem S x A /\ z = st_opair S x (f x)) /\
       (!x. st_mem S x A ==> st_mem S (f x) (B x)))`;;

let st_graph = new_definition
 `st_graph S A (f:V->V) = (@g. !z. st_mem S z g <=> ?x. st_mem S x A /\ z = st_opair S x (f x))`;;

let st_app = new_definition `st_app S = c_app (st_core S)`;;

(* The SetTheory axiom bundle predicate on st_ops *)
let SET_THEORY = new_definition `SetTheory S <=> SetTheoryCore (st_core S)`;;

let () = Printf.printf "[CHECKER FOUNDATION] ST_FROM_CORE\n%!";;
let ST_FROM_CORE = prove
 (`!C:V set_core. SetTheoryCore C ==> SetTheory (ST_ops C)`,
  REWRITE_TAC[SET_THEORY; st_core]);;

let st_omega = new_definition `st_omega S = c_omega (st_core S)`;;
let ST_OMEGA_MEM_TYPEU = prove
 (`!S n. SetTheory S /\ ~(n = 0) ==> st_mem S (st_omega S) (st_typeU S n)`,
  REWRITE_TAC[SET_THEORY; st_mem; st_omega; st_typeU; st_univ] THEN
  MESON_TAC[Set_model_nat.C_OMEGA_MEM_TYU]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_OPAIR_CORE\n%!";;
let ST_OPAIR_CORE = prove
 (`!S a b. st_opair S a b = c_kpair (st_core S) a b`,
  REWRITE_TAC[st_opair; st_upair; c_kpair; c_sing]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_GRAPH_CORE\n%!";;
let ST_GRAPH_CORE = prove
 (`!S A f. SetTheory S ==> st_graph S A f = c_graph (st_core S) f A`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SET_THEORY; st_graph; st_mem; ST_OPAIR_CORE] THEN
  DISCH_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `g:V` THEN BETA_TAC THEN
  EQ_TAC THENL
  [DISCH_TAC THEN MATCH_MP_TAC C_EXT THEN EXISTS_TAC `st_core S` THEN
   ASM_SIMP_TAC[C_MEM_GRAPH];
   DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[C_MEM_GRAPH]]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_PISET_CORE\n%!";;
let ST_PISET_CORE = prove
 (`!S A B. SetTheory S ==> st_piSet S A B = c_piSet (st_core S) A B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SET_THEORY; st_piSet; st_mem; ST_OPAIR_CORE] THEN
  DISCH_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `p:V` THEN BETA_TAC THEN
  SUBGOAL_THEN
   `!g:V. c_mem (st_core S) g (c_piSet (st_core S) A B) <=>
      ?f. (!z. c_mem (st_core S) z g <=> ?x. c_mem (st_core S) x A /\ z = c_kpair (st_core S) x (f x)) /\
          (!x. c_mem (st_core S) x A ==> c_mem (st_core S) (f x) (B x))`
   ASSUME_TAC THENL
  [X_GEN_TAC `g:V` THEN EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `\x:V. c_app (st_core S) g x` THEN
    CONJ_TAC THENL
    [MP_TAC (ISPECL [`st_core S`; `A:V`; `B:V->V`; `g:V`] C_GRAPH_APP_EQ) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV) [GSYM th]) THEN
     ASM_SIMP_TAC[C_MEM_GRAPH];
     ASM_MESON_TAC[C_APP_MEM_PISET]];
    DISCH_THEN (X_CHOOSE_THEN `f:V->V` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `g = c_graph (st_core S) f A` SUBST1_TAC THENL
    [MATCH_MP_TAC C_EXT THEN EXISTS_TAC `st_core S` THEN ASM_SIMP_TAC[C_MEM_GRAPH];
     ASM_MESON_TAC[C_GRAPH_MEM_PISET]]];
   EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC C_EXT THEN EXISTS_TAC `st_core S` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]]);;

(* Two-regime dependent product and lambda abstraction *)
let st_piR = new_definition
  `st_piR S (p:bool) A B =
     st_iteV S p
       (st_truthVal S (!x. st_mem S x A ==> st_mem S (st_pt S) (B x)))
       (st_piSet S A B)`;;

let st_lamR = new_definition
  `st_lamR S (p:bool) A f =
     st_iteV S p (st_pt S) (st_graph S A f)`;;

let st_piV = new_definition
  `st_piV S A B =
     st_piR S (!x. st_mem S x A ==> st_mem S (B x) (st_univ S 0)) A B`;;

let st_lamV = new_definition
  `st_lamV S A f =
     st_lamR S (!x. st_mem S x A ==> f x = st_pt S) A f`;;

let st_appV = new_definition
  `st_appV S B f x =
     st_iteV S (st_mem S (B x) (st_univ S 0)) (st_pt S) (st_app S f x)`;;

(* Fundamental SetTheory lemmas *)
let () = Printf.printf "[CHECKER FOUNDATION] ST_EXT\n%!";;
let ST_EXT = prove
 (`!S x y. SetTheory S /\ (!z. st_mem S z x <=> st_mem S z y) ==> x = y`,
  REWRITE_TAC[SET_THEORY; st_mem] THEN MESON_TAC[C_EXT]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_SUB_REFL\n%!";;
let ST_SUB_REFL = prove
 (`!S A. st_Sub S A A`,
  REWRITE_TAC[st_Sub]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_SUB_TRANS\n%!";;
let ST_SUB_TRANS = prove
 (`!S A B C. st_Sub S A B /\ st_Sub S B C ==> st_Sub S A C`,
  REWRITE_TAC[st_Sub] THEN MESON_TAC[]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_SUB_ANTISYMM\n%!";;
let ST_SUB_ANTISYMM = prove
 (`!S A B. SetTheory S /\ st_Sub S A B /\ st_Sub S B A ==> A = B`,
  REWRITE_TAC[st_Sub] THEN MESON_TAC[ST_EXT]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_MEM_SEP\n%!";;
let ST_MEM_SEP = prove
 (`!S x A P. SetTheory S ==> (st_mem S x (st_sep S A P) <=> st_mem S x A /\ P x)`,
  SIMP_TAC[SET_THEORY; st_mem; st_sep; C_MEM_SEP]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_MEM_UPAIR\n%!";;
let ST_MEM_UPAIR = prove
 (`!S z a b. SetTheory S ==> (st_mem S z (st_upair S a b) <=> z = a \/ z = b)`,
  SIMP_TAC[SET_THEORY; st_mem; st_upair; C_MEM_PAIR]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_MEM_SUNION\n%!";;
let ST_MEM_SUNION = prove
 (`!S z A. SetTheory S ==> (st_mem S z (st_sUnion S A) <=> ?y. st_mem S y A /\ st_mem S z y)`,
  SIMP_TAC[SET_THEORY; st_mem; st_sUnion; C_MEM_UNION]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_UNIV_MEM_SUCC\n%!";;
let ST_UNIV_MEM_SUCC = prove
 (`!S n. SetTheory S ==> st_mem S (st_univ S n) (st_univ S (SUC n))`,
  SIMP_TAC[SET_THEORY; st_mem; st_univ; C_TYU_MEM_SUCC]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_TG_TRANS\n%!";;
let ST_TG_TRANS = prove
 (`!S n x y. SetTheory S /\ ~(n = 0) /\ st_mem S x y /\ st_mem S y (st_tg S n)
    ==> st_mem S x (st_tg S n)`,
  REWRITE_TAC[SET_THEORY; st_mem; st_tg] THEN MESON_TAC[C_TG_POS; C_TG_TRANS]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_SEP_MEM_TG\n%!";;
let ST_SEP_MEM_TG = prove
 (`!S n A P. SetTheory S /\ st_mem S A (st_tg S n)
    ==> st_mem S (st_sep S A P) (st_tg S n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SET_THEORY; st_mem; st_sep; st_tg] THEN
  STRIP_TAC THEN ASM_CASES_TAC `n = 0` THENL
  [UNDISCH_TAC `c_mem (st_core S) A (c_tg (st_core S) n)` THEN
   ASM_SIMP_TAC[c_tg; C_MEM_PROP; C_MEM_SEP] THEN MESON_TAC[];
   MATCH_MP_TAC C_TG_SEP_MEM THEN ASM_MESON_TAC[C_TG_POS]]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_MEM_UNIV_ZERO\n%!";;
let ST_MEM_UNIV_ZERO = prove
 (`!S x. SetTheory S ==> (st_mem S x (st_univ S 0) <=> (!z. st_mem S z x ==> z = st_pt S))`,
  SIMP_TAC[SET_THEORY; st_mem; st_univ; st_pt; C_TYU_ZERO; C_MEM_PROP]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_MEM_TG_ZERO\n%!";;
let ST_MEM_TG_ZERO = prove
 (`!S x. SetTheory S ==> (st_mem S x (st_tg S 0) <=> (!z. st_mem S z x ==> z = st_pt S))`,
  SIMP_TAC[SET_THEORY; st_mem; st_tg; st_pt; c_tg; C_MEM_PROP]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_PT_NOT_MEM_UNIV\n%!";;
let ST_PT_NOT_MEM_UNIV = prove
 (`!S n. SetTheory S ==> ~(st_mem S (st_pt S) (st_univ S n))`,
  SIMP_TAC[SET_THEORY; st_mem; st_pt; st_univ; C_MEM_TYU] THEN MESON_TAC[C_IS_TY_NE_PT]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_GRAPH_MEM_PISET\n%!";;
let ST_GRAPH_MEM_PISET = prove
 (`!S A B f. SetTheory S /\ (!x. st_mem S x A ==> st_mem S (f x) (B x))
   ==> st_mem S (st_graph S A f) (st_piSet S A B)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ST_GRAPH_CORE; ST_PISET_CORE; st_mem] THEN
  MATCH_MP_TAC C_GRAPH_MEM_PISET THEN ASM_MESON_TAC[SET_THEORY; st_mem]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_APP_GRAPH\n%!";;
let ST_APP_GRAPH = prove
 (`!S A f x. SetTheory S /\ st_mem S x A ==> st_app S (st_graph S A f) x = f x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ST_GRAPH_CORE; st_app] THEN
  ASM_MESON_TAC[C_APP_GRAPH; SET_THEORY; st_mem]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_APP_MEM_PISET\n%!";;
let ST_APP_MEM_PISET = prove
 (`!S A B f x. SetTheory S /\ st_mem S f (st_piSet S A B) /\ st_mem S x A
   ==> st_mem S (st_app S f x) (B x)`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[ST_PISET_CORE; st_app; st_mem] THEN ASM_MESON_TAC[C_APP_MEM_PISET; SET_THEORY]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_PISET_NE_PT\n%!";;
let ST_PISET_NE_PT = prove
 (`!S A B. SetTheory S ==> ~(st_piSet S A B = st_pt S)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[ST_PISET_CORE; st_pt] THEN
  MP_TAC (ISPECL [`st_core S`; `A:V`; `B:V->V`] C_STRICT_PISET) THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY; C_STRICT] THEN MESON_TAC[]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_PT_NOT_MEM_PISET\n%!";;
let ST_PT_NOT_MEM_PISET = prove
 (`!S A B. SetTheory S ==> ~(st_mem S (st_pt S) (st_piSet S A B))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[ST_PISET_CORE; st_pt; st_mem] THEN
  MP_TAC (ISPECL [`st_core S`; `A:V`; `B:V->V`] C_STRICT_PISET) THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY; C_STRICT] THEN MESON_TAC[]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_MEM_BUNION\n%!";;
let ST_MEM_BUNION = prove
 (`!S z A B. SetTheory S ==> (st_mem S z (st_bUnion S A B) <=> st_mem S z A \/ st_mem S z B)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[st_bUnion] THEN
  ASM_SIMP_TAC[ST_MEM_SUNION; ST_MEM_UPAIR] THEN MESON_TAC[]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_MEM_TRUTHVAL\n%!";;
let ST_MEM_TRUTHVAL = prove
 (`!S x P. SetTheory S
           ==> (st_mem S x (st_truthVal S P) <=> x = st_pt S /\ P)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[st_truthVal; st_unitSet] THEN
  ASM_SIMP_TAC[ST_MEM_SEP; ST_MEM_UPAIR]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_NOT_MEM_EMPTY\n%!";;
let ST_NOT_MEM_EMPTY = prove
 (`!S x. SetTheory S ==> ~(st_mem S x (st_empty S))`,
  SIMP_TAC[st_empty; ST_MEM_TRUTHVAL]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_EQ_OF_MEM_EQV\n%!";;
let ST_EQ_OF_MEM_EQV = prove
 (`!S x a b. SetTheory S /\ st_mem S x (st_eqv S a b) ==> a = b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[st_eqv] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[ST_MEM_TRUTHVAL]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_MEM_EQV_REFL\n%!";;
let ST_MEM_EQV_REFL = prove
 (`!S a. SetTheory S ==> st_mem S (st_pt S) (st_eqv S a a)`,
  SIMP_TAC[st_eqv; ST_MEM_TRUTHVAL]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_ITEV_TRUE\n%!";;
let ST_ITEV_TRUE = prove
 (`!S (P:bool) X Y. SetTheory S /\ P ==> st_iteV S P X Y = X`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ST_EXT THEN
  EXISTS_TAC `S:st_ops` THEN ASM_REWRITE_TAC[st_iteV] THEN
  ASM_SIMP_TAC[ST_MEM_BUNION; ST_MEM_SEP]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_ITEV_FALSE\n%!";;
let ST_ITEV_FALSE = prove
 (`!S (P:bool) X Y. SetTheory S /\ ~P ==> st_iteV S P X Y = Y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ST_EXT THEN
  EXISTS_TAC `S:st_ops` THEN ASM_REWRITE_TAC[st_iteV] THEN
  ASM_SIMP_TAC[ST_MEM_BUNION; ST_MEM_SEP]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_TRUTHVAL_MEM_UNIV_ZERO\n%!";;
let ST_TRUTHVAL_MEM_UNIV_ZERO = prove
 (`!S P. SetTheory S ==> st_mem S (st_truthVal S P) (st_univ S 0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ST_MEM_UNIV_ZERO; ST_MEM_TRUTHVAL]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_EQV_MEM_UNIV_ZERO\n%!";;
let ST_EQV_MEM_UNIV_ZERO = prove
 (`!S a b. SetTheory S ==> st_mem S (st_eqv S a b) (st_univ S 0)`,
  REWRITE_TAC[st_eqv; ST_TRUTHVAL_MEM_UNIV_ZERO]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_UNIV_CUMUL\n%!";;
let ST_UNIV_CUMUL = prove
 (`!n S x. SetTheory S /\ st_mem S x (st_univ S 0) ==> st_mem S x (st_univ S n)`,
  SIMP_TAC[SET_THEORY; st_mem; st_univ; C_TYU_ZERO; C_PROP_SUBSET_TYU]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_EMPTY_MEM_UNIV\n%!";;
let ST_EMPTY_MEM_UNIV = prove
 (`!S n. SetTheory S ==> st_mem S (st_empty S) (st_univ S n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ST_UNIV_CUMUL THEN
  ASM_REWRITE_TAC[st_empty] THEN ASM_SIMP_TAC[ST_TRUTHVAL_MEM_UNIV_ZERO]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_EMPTY_NE_PT\n%!";;
let ST_EMPTY_NE_PT = prove
 (`!S. SetTheory S ==> ~(st_empty S = st_pt S)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [`S:st_ops`; `0`] ST_EMPTY_MEM_UNIV) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[ST_PT_NOT_MEM_UNIV]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_EMPTY_MEM_TYPEU\n%!";;
let ST_EMPTY_MEM_TYPEU = prove
 (`!S n. SetTheory S ==> st_mem S (st_empty S) (st_typeU S n)`,
  SIMP_TAC[st_typeU; ST_EMPTY_MEM_UNIV]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_TYPEU_NE_PT\n%!";;
let ST_TYPEU_NE_PT = prove
 (`!S n. SetTheory S ==> ~(st_typeU S n = st_pt S)`,
  REWRITE_TAC[st_typeU; st_univ; st_pt; SET_THEORY] THEN MESON_TAC[C_STRICT_TYU; C_STRICT]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_ISTY_TYPEU\n%!";;
let ST_ISTY_TYPEU = prove
 (`!S n. SetTheory S ==> st_IsTy S (st_typeU S n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[st_IsTy; st_Strict1] THEN
  ASM_SIMP_TAC[ST_TYPEU_NE_PT] THEN DISJ2_TAC THEN
  REWRITE_TAC[st_typeU] THEN
  ASM_SIMP_TAC[ST_MEM_SEP; ST_PT_NOT_MEM_UNIV]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_ISTY_OF_MEM_TYPEU\n%!";;
let ST_ISTY_CORE = prove
 (`!S A. SetTheory S ==> (st_IsTy S A <=> c_isTy (st_core S) A)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SET_THEORY] THEN DISCH_TAC THEN
  REWRITE_TAC[st_IsTy; st_Strict1; st_mem; st_univ; st_pt; C_TYU_ZERO;
              C_IS_TY; C_STRICT] THEN
  ASM_MESON_TAC[C_MEM_PROP; C_PT_NOT_MEM_PROP]);;

let ST_ISTY_OF_MEM_TYPEU = prove
 (`!S n A. SetTheory S /\ st_mem S A (st_typeU S n) ==> st_IsTy S A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[ST_ISTY_CORE] THEN
  MP_TAC (ISPECL [`st_core S`; `n:num`; `A:V`] C_MEM_TYU) THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY; GSYM st_univ; GSYM st_mem;
                 GSYM st_typeU] THEN MESON_TAC[]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_ISTY_PIV\n%!";;
let ST_ISTY_PIV = prove
 (`!S A B. SetTheory S ==> st_IsTy S (st_piV S A B)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[st_piV; st_piR] THEN
  ASM_CASES_TAC `!x. st_mem S x A ==> st_mem S (B x) (st_univ S 0)` THENL
  [ASM_SIMP_TAC[ST_ITEV_TRUE] THEN REWRITE_TAC[st_IsTy] THEN CONJ_TAC THENL
   [MP_TAC (ISPECL [`S:st_ops`; `!x. st_mem S x A ==> st_mem S (st_pt S) (B x)`]
              ST_TRUTHVAL_MEM_UNIV_ZERO) THEN
    ASM_MESON_TAC[ST_PT_NOT_MEM_UNIV];
    DISJ1_TAC THEN
    MP_TAC (ISPECL [`S:st_ops`; `!x. st_mem S x A ==> st_mem S (st_pt S) (B x)`]
              ST_TRUTHVAL_MEM_UNIV_ZERO) THEN
    ASM_SIMP_TAC[ST_MEM_TRUTHVAL]];
   ASM_SIMP_TAC[ST_ITEV_FALSE] THEN REWRITE_TAC[st_IsTy; st_Strict1] THEN
   ASM_SIMP_TAC[ST_PISET_NE_PT; ST_PT_NOT_MEM_PISET]]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_NE_PT_OF_ISTY\n%!";;
let ST_NE_PT_OF_ISTY = prove
 (`!S B y.
     st_IsTy S B /\ ~(st_mem S B (st_univ S 0)) /\ st_mem S y B
     ==> ~(y = st_pt S)`,
  REWRITE_TAC[st_IsTy; st_Strict1] THEN MESON_TAC[]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_LAMV_TRUE\n%!";;
let ST_LAMV_TRUE = prove
 (`!S A f. SetTheory S /\ (!x. st_mem S x A ==> f x = st_pt S)
           ==> st_lamV S A f = st_pt S`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[st_lamV; st_lamR] THEN
  ASM_SIMP_TAC[ST_ITEV_TRUE]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_LAMV_FALSE\n%!";;
let ST_LAMV_FALSE = prove
 (`!S A f. SetTheory S /\ ~(!x. st_mem S x A ==> f x = st_pt S)
           ==> st_lamV S A f = st_graph S A f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[st_lamV; st_lamR] THEN
  ASM_SIMP_TAC[ST_ITEV_FALSE]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_PIV_TRUE\n%!";;
let ST_PIV_TRUE = prove
 (`!S A B. SetTheory S /\ (!x. st_mem S x A ==> st_mem S (B x) (st_univ S 0))
           ==> st_piV S A B = st_truthVal S (!x. st_mem S x A ==> st_mem S (st_pt S) (B x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[st_piV; st_piR] THEN
  ASM_SIMP_TAC[ST_ITEV_TRUE]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_PIV_FALSE\n%!";;
let ST_PIV_FALSE = prove
 (`!S A B. SetTheory S /\ ~(!x. st_mem S x A ==> st_mem S (B x) (st_univ S 0))
           ==> st_piV S A B = st_piSet S A B`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[st_piV; st_piR] THEN
  ASM_SIMP_TAC[ST_ITEV_FALSE]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_NOT_PTBODY_OF_NOT_PROPFIBRES\n%!";;
let ST_NOT_PTBODY_OF_NOT_PROPFIBRES = prove
 (`!S A B f.
     (!x. st_mem S x A ==> st_mem S (f x) (B x)) /\
     (!x. st_mem S x A ==> st_IsTy S (B x)) /\
     ~(!x. st_mem S x A ==> st_mem S (B x) (st_univ S 0))
     ==> ~(!x. st_mem S x A ==> f x = st_pt S)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[st_IsTy; st_Strict1] THEN MESON_TAC[]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_PTBODY_OF_PROPFIBRES\n%!";;
let ST_PTBODY_OF_PROPFIBRES = prove
 (`!S A B f.
     SetTheory S /\
     (!x. st_mem S x A ==> st_mem S (f x) (B x)) /\
     (!x. st_mem S x A ==> st_mem S (B x) (st_univ S 0))
     ==> (!x. st_mem S x A ==> f x = st_pt S) /\
         (!x. st_mem S x A ==> st_mem S (st_pt S) (B x))`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[ST_MEM_UNIV_ZERO] THEN MESON_TAC[]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_LAMV_MEM\n%!";;
let ST_LAMV_MEM = prove
 (`!S A B f.
     SetTheory S /\
     (!x. st_mem S x A ==> st_mem S (f x) (B x)) /\
     (!x. st_mem S x A ==> st_IsTy S (B x))
     ==> st_mem S (st_lamV S A f) (st_piV S A B)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `!x. st_mem S x A ==> st_mem S (B x) (st_univ S 0)` THENL
  [MP_TAC (ISPECL [`S:st_ops`; `A:V`; `B:V->V`; `f:V->V`] ST_PTBODY_OF_PROPFIBRES) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   ASM_SIMP_TAC[ST_LAMV_TRUE; ST_PIV_TRUE; ST_MEM_TRUTHVAL];
   MP_TAC (ISPECL [`S:st_ops`; `A:V`; `B:V->V`; `f:V->V`] ST_NOT_PTBODY_OF_NOT_PROPFIBRES) THEN
   ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   ASM_SIMP_TAC[ST_LAMV_FALSE; ST_PIV_FALSE; ST_GRAPH_MEM_PISET]]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_APP_MEM_PIV\n%!";;
let ST_APP_MEM_PIV = prove
 (`!S A B f a.
     SetTheory S /\
     st_mem S f (st_piV S A B) /\
     st_mem S a A /\
     ~(f = st_pt S)
     ==> st_mem S (st_app S f a) (B a)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `!x. st_mem S x A ==> st_mem S (B x) (st_univ S 0)` THENL
  [STRIP_TAC THEN
   MP_TAC (ISPECL [`S:st_ops`; `A:V`; `B:V->V`] ST_PIV_TRUE) THEN
   ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   UNDISCH_TAC `st_mem S f (st_piV S A B)` THEN
   ASM_SIMP_TAC[ST_MEM_TRUTHVAL];
   STRIP_TAC THEN
   MP_TAC (ISPECL [`S:st_ops`; `A:V`; `B:V->V`] ST_PIV_FALSE) THEN
   ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   MATCH_MP_TAC ST_APP_MEM_PISET THEN EXISTS_TAC `A:V` THEN
   UNDISCH_TAC `st_mem S f (st_piV S A B)` THEN
   ASM_SIMP_TAC[]]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_APP_LAMV\n%!";;
let ST_APP_LAMV = prove
 (`!S A f a.
     SetTheory S /\ st_mem S a A /\
     ~(!x. st_mem S x A ==> f x = st_pt S)
     ==> st_app S (st_lamV S A f) a = f a`,
  SIMP_TAC[ST_LAMV_FALSE; ST_APP_GRAPH]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_PISET_MEM_UNIV\n%!";;
let ST_PISET_MEM_UNIV = prove
 (`!S m n A B. SetTheory S /\ ~(MAX m n = 0) /\
    st_mem S A (st_univ S m) /\ (!x. st_mem S x A ==> st_mem S (B x) (st_univ S n))
    ==> st_mem S (st_piSet S A B) (st_univ S (MAX m n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[ST_PISET_CORE; st_mem; st_univ] THEN
  MATCH_MP_TAC C_PISET_MEM_TYU THEN
  ASM_MESON_TAC[SET_THEORY; st_mem; st_univ; C_TYU_MONO; LE_MAX_BOUND]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_APP_PT\n%!";;
let ST_APP_PT = prove
 (`!S x. SetTheory S ==> st_app S (st_pt S) x = st_pt S`,
  SIMP_TAC[SET_THEORY; st_app; st_pt; C_APP_PT]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_APP_LAMV_ALL\n%!";;
let ST_APP_LAMV_ALL = prove
 (`!S A f a.
     SetTheory S /\ st_mem S a A
     ==> st_app S (st_lamV S A f) a = f a`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `!x. st_mem S x A ==> f x = st_pt S` THENL
  [ASM_SIMP_TAC[ST_LAMV_TRUE; ST_APP_PT] THEN ASM_MESON_TAC[];
   ASM_SIMP_TAC[ST_LAMV_FALSE; ST_APP_GRAPH]]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_APP_MEM_PIV_ALL\n%!";;
let ST_APP_MEM_PIV_ALL = prove
 (`!S A B f a.
     SetTheory S /\
     st_mem S f (st_piV S A B) /\
     st_mem S a A
     ==> st_mem S (st_app S f a) (B a)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `!x. st_mem S x A ==> st_mem S (B x) (st_univ S 0)` THENL
  [STRIP_TAC THEN
   MP_TAC (ISPECL [`S:st_ops`; `A:V`; `B:V->V`] ST_PIV_TRUE) THEN
   ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   UNDISCH_TAC `st_mem S f (st_piV S A B)` THEN
   ASM_SIMP_TAC[ST_MEM_TRUTHVAL; ST_APP_PT];
   STRIP_TAC THEN
   MP_TAC (ISPECL [`S:st_ops`; `A:V`; `B:V->V`] ST_PIV_FALSE) THEN
   ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   MATCH_MP_TAC ST_APP_MEM_PISET THEN EXISTS_TAC `A:V` THEN
   UNDISCH_TAC `st_mem S f (st_piV S A B)` THEN
   ASM_SIMP_TAC[]]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_MEM_UNIV_OF_MEM_TYPEU\n%!";;
let ST_MEM_UNIV_OF_MEM_TYPEU = prove
 (`!S n A. SetTheory S /\ st_mem S A (st_typeU S n) ==> st_mem S A (st_univ S n)`,
  GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THEN
  REWRITE_TAC[st_typeU; NOT_SUC; IMP_CONJ] THEN SIMP_TAC[ST_MEM_SEP]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_TYPEU_MEM_TYPEU_SUCC\n%!";;
let ST_TYPEU_MEM_TYPEU_SUCC = prove
 (`!S n. SetTheory S ==> st_mem S (st_typeU S n) (st_typeU S (SUC n))`,
  REWRITE_TAC[st_typeU] THEN MATCH_ACCEPT_TAC ST_UNIV_MEM_SUCC);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_PIV_MEM_TYPEU\n%!";;
let ST_PIV_MEM_TYPEU = prove
 (`!S u v A B. SetTheory S /\ st_mem S A (st_typeU S u) /\
    (!x. st_mem S x A ==> st_mem S (B x) (st_typeU S v))
    ==> st_mem S (st_piV S A B) (st_typeU S (imax_nat u v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[st_typeU] THEN STRIP_TAC THEN
  ASM_CASES_TAC `!x. st_mem S x A ==> st_mem S (B x) (st_univ S 0)` THENL
  [ASM_SIMP_TAC[ST_PIV_TRUE] THEN MATCH_MP_TAC ST_UNIV_CUMUL THEN
   ASM_SIMP_TAC[ST_TRUTHVAL_MEM_UNIV_ZERO];
   SUBGOAL_THEN `~(v = 0)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
   ASM_SIMP_TAC[ST_PIV_FALSE; imax_nat] THEN MATCH_MP_TAC ST_PISET_MEM_UNIV THEN
   ASM_REWRITE_TAC[] THEN REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN
   ASM_MESON_TAC[LE_0]]);;

(* These equalities connect the actual operators used by interp/Denotes
   to the replacement model. They are not additional SetTheory fields. *)
let () = Printf.printf "[CHECKER FOUNDATION] ST_TRUTHVAL_CORE\n%!";;
let ST_TRUTHVAL_CORE = prove
 (`!S p. SetTheory S ==> st_truthVal S p = c_truthVal (st_core S) p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ST_EXT THEN
  EXISTS_TAC `S:st_ops` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ST_MEM_TRUTHVAL] THEN REWRITE_TAC[st_mem; st_pt] THEN
  ASM_SIMP_TAC[C_MEM_TRUTHVAL; GSYM SET_THEORY] THEN MESON_TAC[]);;

let ST_EMPTY_CORE = prove
 (`!S. SetTheory S ==> st_empty S = c_empty (st_core S)`,
  SIMP_TAC[st_empty; ST_TRUTHVAL_CORE; c_truthVal]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_LAMV_CORE\n%!";;
let ST_LAMV_CORE = prove
 (`!S A f. SetTheory S ==> st_lamV S A f = c_lamV (st_core S) A f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[c_lamV; c_lamR; C_PTN_ZERO; st_lamV; st_lamR; st_mem; st_pt] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[ST_ITEV_TRUE; ST_ITEV_FALSE; ST_GRAPH_CORE; st_pt]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_PIV_CORE\n%!";;
let ST_PIV_CORE = prove
 (`!S A B. SetTheory S ==> st_piV S A B = c_piV (st_core S) A B`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[c_piV; c_piR; C_PROPN_ZERO; st_piV; st_piR;
              st_mem; st_pt; st_univ; C_TYU_ZERO] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[ST_ITEV_TRUE; ST_ITEV_FALSE; ST_PISET_CORE;
                                 ST_TRUTHVAL_CORE] THEN
  AP_TERM_TAC THEN ASM_MESON_TAC[C_MEM_PROP; SET_THEORY]);;

let () = Printf.printf "[CHECKER FOUNDATION] ST_SFST_OPAIR\n%!";;
let ST_SFST_OPAIR = prove
 (`!S a b. SetTheory S ==> st_sfst S (st_opair S a b) = a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SET_THEORY; st_sfst; ST_OPAIR_CORE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?x y. c_kpair (st_core S) a b = c_kpair (st_core S) x y`
    ASSUME_TAC THENL [MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `x:V` THEN BETA_TAC THEN
  ASM_SIMP_TAC[C_KPAIR_INJ] THEN MESON_TAC[]);;

let ST_SSND_OPAIR = prove
 (`!S a b. SetTheory S ==> st_ssnd S (st_opair S a b) = b`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[st_ssnd] THEN
  ASM_SIMP_TAC[ST_SFST_OPAIR; ST_OPAIR_CORE] THEN
  SUBGOAL_THEN `?x y. c_kpair (st_core S) a b = c_kpair (st_core S) x y`
    ASSUME_TAC THENL [MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `y:V` THEN BETA_TAC THEN
  ASM_SIMP_TAC[C_KPAIR_INJ; GSYM SET_THEORY] THEN MESON_TAC[]);;

let ST_SFST_PT = prove
 (`!S. SetTheory S ==> st_sfst S (st_pt S) = st_pt S`,
  SIMP_TAC[SET_THEORY; st_sfst; st_pt; C_PT_NE_KPAIR]);;
let ST_SSND_PT = prove
 (`!S. SetTheory S ==> st_ssnd S (st_pt S) = st_pt S`,
  SIMP_TAC[SET_THEORY; st_ssnd; st_pt; C_PT_NE_KPAIR]);;
let ST_PROJ_PT = prove
 (`!S n. SetTheory S ==> st_proj S n (st_pt S) = st_pt S`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[st_proj; ST_SFST_PT; ST_SSND_PT]);;
let ST_FIELD_PROJ = prove
 (`!n S p. st_field S n p=st_proj S n p`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[st_field;st_proj]);;

let SET_THEORY_EXISTS_IFF_CORE = prove
 (`(?S. SetTheory S) <=> (?C:V set_core. SetTheoryCore C)`,
  EQ_TAC THENL
  [REWRITE_TAC[SET_THEORY] THEN MESON_TAC[];
   MESON_TAC[ST_FROM_CORE]]);;

let ST_PT_INHABITED = prove
 (`!S. SetTheory S ==> ?x. st_mem S x (st_pt S)`,
  REWRITE_TAC[SET_THEORY; st_mem; st_pt] THEN MESON_TAC[C_PT_INHABITED]);;

let ST_TYPEU_NOT_TRANSITIVE = prove
 (`!S n. SetTheory S ==>
   ~(!x y. st_mem S x y /\ st_mem S y (st_typeU S n) ==> st_mem S x (st_typeU S n))`,
  SIMP_TAC[SET_THEORY; st_mem; st_typeU; st_univ; C_TYU_NOT_TRANSITIVE]);;


let checker_foundation_theorems = [
  "IMAX_NAT_ZERO_RIGHT", IMAX_NAT_ZERO_RIGHT;
  "IMAX_NAT_SUCC_RIGHT", IMAX_NAT_SUCC_RIGHT;
  "LE_MAX_BOUND", LE_MAX_BOUND;
  "ST_FROM_CORE", ST_FROM_CORE;
  "ST_OPAIR_CORE", ST_OPAIR_CORE;
  "ST_GRAPH_CORE", ST_GRAPH_CORE;
  "ST_PISET_CORE", ST_PISET_CORE;
  "ST_EXT", ST_EXT;
  "ST_SUB_REFL", ST_SUB_REFL;
  "ST_SUB_TRANS", ST_SUB_TRANS;
  "ST_SUB_ANTISYMM", ST_SUB_ANTISYMM;
  "ST_MEM_SEP", ST_MEM_SEP;
  "ST_MEM_UPAIR", ST_MEM_UPAIR;
  "ST_MEM_SUNION", ST_MEM_SUNION;
  "ST_UNIV_MEM_SUCC", ST_UNIV_MEM_SUCC;
  "ST_TG_TRANS", ST_TG_TRANS;
  "ST_SEP_MEM_TG", ST_SEP_MEM_TG;
  "ST_MEM_UNIV_ZERO", ST_MEM_UNIV_ZERO;
  "ST_MEM_TG_ZERO", ST_MEM_TG_ZERO;
  "ST_PT_NOT_MEM_UNIV", ST_PT_NOT_MEM_UNIV;
  "ST_GRAPH_MEM_PISET", ST_GRAPH_MEM_PISET;
  "ST_APP_GRAPH", ST_APP_GRAPH;
  "ST_APP_MEM_PISET", ST_APP_MEM_PISET;
  "ST_PISET_NE_PT", ST_PISET_NE_PT;
  "ST_PT_NOT_MEM_PISET", ST_PT_NOT_MEM_PISET;
  "ST_MEM_BUNION", ST_MEM_BUNION;
  "ST_MEM_TRUTHVAL", ST_MEM_TRUTHVAL;
  "ST_NOT_MEM_EMPTY", ST_NOT_MEM_EMPTY;
  "ST_EQ_OF_MEM_EQV", ST_EQ_OF_MEM_EQV;
  "ST_MEM_EQV_REFL", ST_MEM_EQV_REFL;
  "ST_ITEV_TRUE", ST_ITEV_TRUE;
  "ST_ITEV_FALSE", ST_ITEV_FALSE;
  "ST_TRUTHVAL_MEM_UNIV_ZERO", ST_TRUTHVAL_MEM_UNIV_ZERO;
  "ST_EQV_MEM_UNIV_ZERO", ST_EQV_MEM_UNIV_ZERO;
  "ST_UNIV_CUMUL", ST_UNIV_CUMUL;
  "ST_EMPTY_MEM_UNIV", ST_EMPTY_MEM_UNIV;
  "ST_EMPTY_NE_PT", ST_EMPTY_NE_PT;
  "ST_EMPTY_MEM_TYPEU", ST_EMPTY_MEM_TYPEU;
  "ST_TYPEU_NE_PT", ST_TYPEU_NE_PT;
  "ST_ISTY_TYPEU", ST_ISTY_TYPEU;
  "ST_ISTY_CORE", ST_ISTY_CORE;
  "ST_ISTY_OF_MEM_TYPEU", ST_ISTY_OF_MEM_TYPEU;
  "ST_ISTY_PIV", ST_ISTY_PIV;
  "ST_NE_PT_OF_ISTY", ST_NE_PT_OF_ISTY;
  "ST_LAMV_TRUE", ST_LAMV_TRUE;
  "ST_LAMV_FALSE", ST_LAMV_FALSE;
  "ST_PIV_TRUE", ST_PIV_TRUE;
  "ST_PIV_FALSE", ST_PIV_FALSE;
  "ST_NOT_PTBODY_OF_NOT_PROPFIBRES", ST_NOT_PTBODY_OF_NOT_PROPFIBRES;
  "ST_PTBODY_OF_PROPFIBRES", ST_PTBODY_OF_PROPFIBRES;
  "ST_LAMV_MEM", ST_LAMV_MEM;
  "ST_APP_MEM_PIV", ST_APP_MEM_PIV;
  "ST_APP_LAMV", ST_APP_LAMV;
  "ST_PISET_MEM_UNIV", ST_PISET_MEM_UNIV;
  "ST_APP_PT", ST_APP_PT;
  "ST_APP_LAMV_ALL", ST_APP_LAMV_ALL;
  "ST_APP_MEM_PIV_ALL", ST_APP_MEM_PIV_ALL;
  "ST_MEM_UNIV_OF_MEM_TYPEU", ST_MEM_UNIV_OF_MEM_TYPEU;
  "ST_TYPEU_MEM_TYPEU_SUCC", ST_TYPEU_MEM_TYPEU_SUCC;
  "ST_PIV_MEM_TYPEU", ST_PIV_MEM_TYPEU;
  "ST_TRUTHVAL_CORE", ST_TRUTHVAL_CORE;
  "ST_EMPTY_CORE", ST_EMPTY_CORE;
  "ST_LAMV_CORE", ST_LAMV_CORE;
  "ST_PIV_CORE", ST_PIV_CORE;
  "ST_SFST_OPAIR", ST_SFST_OPAIR;
  "ST_SSND_OPAIR", ST_SSND_OPAIR;
  "ST_SFST_PT", ST_SFST_PT;
  "ST_SSND_PT", ST_SSND_PT;
  "ST_PROJ_PT", ST_PROJ_PT;
  "ST_FIELD_PROJ", ST_FIELD_PROJ;
  "SET_THEORY_EXISTS_IFF_CORE", SET_THEORY_EXISTS_IFF_CORE;
  "ST_PT_INHABITED", ST_PT_INHABITED;
  "ST_TYPEU_NOT_TRANSITIVE", ST_TYPEU_NOT_TRANSITIVE
  ;"ST_OMEGA_MEM_TYPEU", ST_OMEGA_MEM_TYPEU
];;
let () =
  List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name))
    checker_foundation_theorems;
  Printf.printf "[CHECKER FOUNDATION AUDIT] %d closed theorems.\n%!"
    (List.length checker_foundation_theorems);;
