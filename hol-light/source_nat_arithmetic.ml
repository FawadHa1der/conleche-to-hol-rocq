(* Natural arithmetic for the native source dispatcher. Euclid's recursion
   uses a proved sufficient finite bound; this bound is not a checker guard. *)
let SOURCE_NAT_GCD_FUEL = new_recursive_definition num_RECURSION
 `(!a b. source_natGcdFuel 0 a b = a) /\
  (!n a b. source_natGcdFuel (SUC n) a b = if b = 0 then a else source_natGcdFuel n b (a MOD b))`;;
let SOURCE_NAT_GCD = new_definition
 `source_natGcd a b = source_natGcdFuel (SUC b) a b`;;
let SOURCE_NAT_GCD_FUEL_STABLE = prove
 (`!b n m a. b < n /\ b < m ==> source_natGcdFuel n a b = source_natGcdFuel m a b`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `b:num` THEN DISCH_THEN(fun ih ->
  MAP_EVERY X_GEN_TAC [`n:num`; `m:num`; `a:num`] THEN
  MP_TAC(SPEC `n:num` num_CASES) THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `n0:num` SUBST_ALL_TAC)) THENL
   [REWRITE_TAC[LT]; ALL_TAC] THEN
  MP_TAC(SPEC `m:num` num_CASES) THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `m0:num` SUBST_ALL_TAC)) THENL
   [REWRITE_TAC[LT]; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_NAT_GCD_FUEL] THEN ASM_CASES_TAC `b = 0` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `a MOD b < b` ASSUME_TAC THENL [ASM_REWRITE_TAC[MOD_LT_EQ]; ALL_TAC] THEN
  MATCH_MP_TAC(MATCH_MP (SPEC `a MOD b` ih) (ASSUME `a MOD b < b`)) THEN
  ASM_MESON_TAC[LT_SUC_LE; LTE_TRANS]));;
let SOURCE_NAT_GCD_ZERO = prove
 (`!a. source_natGcd a 0 = a`, REWRITE_TAC[SOURCE_NAT_GCD; SOURCE_NAT_GCD_FUEL]);;
let SOURCE_NAT_GCD_STEP = prove
 (`!a b. ~(b = 0) ==> source_natGcd a b = source_natGcd b (a MOD b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_REWRITE_TAC LAND_CONV [SOURCE_NAT_GCD] THEN
  GEN_REWRITE_TAC LAND_CONV [SOURCE_NAT_GCD_FUEL] THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[SOURCE_NAT_GCD] THEN
  MATCH_MP_TAC(SPECL [`a MOD b`; `b:num`; `SUC (a MOD b)`; `b:num`] SOURCE_NAT_GCD_FUEL_STABLE) THEN
  ASM_REWRITE_TAC[MOD_LT_EQ; LT]);;
let SOURCE_HALF_LT_POS = prove
 (`!n. ~(n = 0) ==> n DIV 2 < n`,
  SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN REWRITE_TAC[num_CONV `2`; ONE; MULT_CLAUSES; ADD_CLAUSES; LT_ADD; LT_NZ]);;
let SOURCE_HALF_SUM_DECREASES = prove
 (`!a b. ~(a = 0 /\ b = 0) ==> a DIV 2 + b DIV 2 < a + b`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `a = 0` THENL
   [ASM_REWRITE_TAC[DIV_0; ADD_CLAUSES] THEN ASM_MESON_TAC[SOURCE_HALF_LT_POS];
    MATCH_MP_TAC LTE_ADD2 THEN ASM_SIMP_TAC[SOURCE_HALF_LT_POS; DIV_LE]]);;
let SOURCE_NAT_BIT_FUEL = new_recursive_definition num_RECURSION
 `(!f a b. source_natBitFuel f 0 a b = 0) /\
  (!n f a b. source_natBitFuel f (SUC n) a b = if a = 0 /\ b = 0 then 0 else
    (if f (ODD a) (ODD b) then 1 else 0) + 2 * source_natBitFuel f n (a DIV 2) (b DIV 2))`;;
let SOURCE_NAT_BITWISE = new_definition
 `source_natBitwise f a b = source_natBitFuel f (SUC (a+b)) a b`;;
let SOURCE_NAT_LAND = new_definition `source_natLand = source_natBitwise (\x y. x /\ y)`;;
let SOURCE_NAT_LOR = new_definition `source_natLor = source_natBitwise (\x y. x \/ y)`;;
let SOURCE_NAT_LXOR = new_definition `source_natLxor = source_natBitwise (\x y. ~(x <=> y))`;;
let SOURCE_NAT_BIT_FUEL_STABLE = prove
 (`!s a b n m f. a+b=s /\ s<n /\ s<m ==> source_natBitFuel f n a b = source_natBitFuel f m a b`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `s:num` THEN DISCH_THEN(fun ih ->
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `n:num`; `m:num`; `f:bool->bool->bool`] THEN
  MP_TAC(SPEC `n:num` num_CASES) THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `n0:num` SUBST_ALL_TAC)) THENL
   [REWRITE_TAC[LT]; ALL_TAC] THEN
  MP_TAC(SPEC `m:num` num_CASES) THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `m0:num` SUBST_ALL_TAC)) THENL
   [REWRITE_TAC[LT]; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_NAT_BIT_FUEL] THEN ASM_CASES_TAC `a=0 /\ b=0` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `a DIV 2 + b DIV 2 < s` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_HALF_SUM_DECREASES]; ALL_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(MATCH_MP (SPEC `a DIV 2 + b DIV 2` ih) (ASSUME `a DIV 2 + b DIV 2 < s`)) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LT_SUC_LE; LTE_TRANS]));;
let SOURCE_NAT_BITWISE_ZERO = prove
 (`!f. source_natBitwise f 0 0 = 0`, REWRITE_TAC[SOURCE_NAT_BITWISE; SOURCE_NAT_BIT_FUEL]);;
let SOURCE_NAT_BITWISE_STEP = prove
 (`!f a b. ~(a=0 /\ b=0) ==> source_natBitwise f a b =
    (if f (ODD a) (ODD b) then 1 else 0) + 2 * source_natBitwise f (a DIV 2) (b DIV 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_REWRITE_TAC LAND_CONV [SOURCE_NAT_BITWISE] THEN
  GEN_REWRITE_TAC LAND_CONV [SOURCE_NAT_BIT_FUEL] THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[SOURCE_NAT_BITWISE] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(SPECL [`a DIV 2 + b DIV 2`; `a DIV 2`; `b DIV 2`; `a+b`; `SUC (a DIV 2 + b DIV 2)`; `f:bool->bool->bool`]
    SOURCE_NAT_BIT_FUEL_STABLE) THEN ASM_SIMP_TAC[SOURCE_HALF_SUM_DECREASES; LT]);;
(* The recurrences characterize the functions uniquely, permitting the
   accepted source recurrence certificates to identify these exact values. *)
let SOURCE_NAT_GCD_UNIQUE = prove
 (`!g. (!a. g a 0 = a) /\ (!a b. ~(b=0) ==> g a b = g b (a MOD b)) ==>
    !a b. g a b = source_natGcd a b`,
  GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN `!b a. g a b = source_natGcd a b` MP_TAC THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN X_GEN_TAC `a:num` THEN
    ASM_CASES_TAC `b=0` THEN ASM_SIMP_TAC[SOURCE_NAT_GCD_ZERO] THEN
    ASM_SIMP_TAC[SOURCE_NAT_GCD_STEP; MOD_LT_EQ]; MESON_TAC[]]);;
let SOURCE_NAT_BITWISE_UNIQUE = prove
 (`!f g. g 0 0 = 0 /\ (!a b. ~(a=0 /\ b=0) ==>
    g a b = (if f (ODD a) (ODD b) then 1 else 0) + 2 * g (a DIV 2) (b DIV 2)) ==>
    !a b. g a b = source_natBitwise f a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!s a b. a+b=s ==> g a b = source_natBitwise f a b` MP_TAC THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `s:num` THEN DISCH_THEN(fun ih ->
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN DISCH_TAC THEN ASM_CASES_TAC `a=0 /\ b=0` THENL
     [ASM_MESON_TAC[SOURCE_NAT_BITWISE_ZERO];
      SUBGOAL_THEN `a DIV 2 + b DIV 2 < s` ASSUME_TAC THENL
       [ASM_MESON_TAC[SOURCE_HALF_SUM_DECREASES]; ALL_TAC] THEN
      SUBGOAL_THEN `g (a DIV 2) (b DIV 2) = source_natBitwise f (a DIV 2) (b DIV 2)` ASSUME_TAC THENL
       [MATCH_MP_TAC(MATCH_MP(SPEC `a DIV 2 + b DIV 2` ih) (ASSUME `a DIV 2 + b DIV 2 < s`)) THEN REFL_TAC;
        ASM_SIMP_TAC[SOURCE_NAT_BITWISE_STEP]]]);
    MESON_TAC[]]);;
let source_nat_arithmetic_theorems = [
 "SOURCE_NAT_GCD_FUEL_STABLE",SOURCE_NAT_GCD_FUEL_STABLE;
 "SOURCE_NAT_GCD_ZERO",SOURCE_NAT_GCD_ZERO;
 "SOURCE_NAT_GCD_STEP",SOURCE_NAT_GCD_STEP;
 "SOURCE_HALF_LT_POS",SOURCE_HALF_LT_POS;
 "SOURCE_HALF_SUM_DECREASES",SOURCE_HALF_SUM_DECREASES;
 "SOURCE_NAT_BIT_FUEL_STABLE",SOURCE_NAT_BIT_FUEL_STABLE;
 "SOURCE_NAT_BITWISE_ZERO",SOURCE_NAT_BITWISE_ZERO;
 "SOURCE_NAT_BITWISE_STEP",SOURCE_NAT_BITWISE_STEP;
 "SOURCE_NAT_GCD_UNIQUE",SOURCE_NAT_GCD_UNIQUE;
 "SOURCE_NAT_BITWISE_UNIQUE",SOURCE_NAT_BITWISE_UNIQUE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT ARITHMETIC VERIFIED] %s\n%!" name) source_nat_arithmetic_theorems;;
