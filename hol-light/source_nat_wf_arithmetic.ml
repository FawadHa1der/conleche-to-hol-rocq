(* Arithmetic identities in the same orientation as the pinned WF clauses.
   GCD's source recursion tests its first operand, while the native bounded
   Euclidean evaluator recurses on its second operand. *)
open Source_nat_arithmetic;;
let SOURCE_NAT_GCD_SYMMETRIC = prove
 (`!a b. source_natGcd a b=source_natGcd b a`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`a:num`;`b:num`] LT_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (DISJ_CASES_THEN ASSUME_TAC)) THENL
   [SUBGOAL_THEN `~(b=0)` ASSUME_TAC THENL [ASM_MESON_TAC[LT]; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [MATCH_MP(SPECL [`a:num`;`b:num`] SOURCE_NAT_GCD_STEP)(ASSUME `~(b=0)`)] THEN
    ASM_SIMP_TAC[MOD_LT];
    SUBGOAL_THEN `~(a=0)` ASSUME_TAC THENL [ASM_MESON_TAC[LT]; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [MATCH_MP(SPECL [`b:num`;`a:num`] SOURCE_NAT_GCD_STEP)(ASSUME `~(a=0)`)] THEN
    ASM_SIMP_TAC[MOD_LT];
    ASM_REWRITE_TAC[]]);;
let SOURCE_NAT_GCD_ZERO_LEFT = prove
 (`!b. source_natGcd 0 b=b`,
  ONCE_REWRITE_TAC[SOURCE_NAT_GCD_SYMMETRIC] THEN REWRITE_TAC[SOURCE_NAT_GCD_ZERO]);;
let SOURCE_NAT_GCD_FIRST_STEP = prove
 (`!a b. ~(a=0) ==> source_natGcd a b=source_natGcd(b MOD a)a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`b:num`;`a:num`] SOURCE_NAT_GCD_STEP) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[SOURCE_NAT_GCD_SYMMETRIC]);;
let SOURCE_NAT_DIV_SUB_STEP = prove
 (`!a b. ~(b=0) /\ b<=a ==> a DIV b=SUC((a-b) DIV b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN `b+(a-b)=a` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUB_ADD; ADD_SYM]; ALL_TAC] THEN
  MP_TAC(SPECL [`1`;`a-b`;`b:num`] (CONJUNCT1 DIV_MULT_ADD)) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; ONE; ADD_CLAUSES]);;
let SOURCE_NAT_MOD_SUB_STEP = prove
 (`!a b. b<=a ==> a MOD b=(a-b) MOD b`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN `b+(a-b)=a` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUB_ADD; ADD_SYM]; ALL_TAC] THEN
  MP_TAC(SPECL [`1`;`b:num`;`a-b`] (CONJUNCT1 MOD_MULT_ADD)) THEN ASM_REWRITE_TAC[MULT_CLAUSES]);;
let SOURCE_NAT_SUB_DECREASES = prove
 (`!a b. ~(b=0) /\ b<=a ==> a-b<a`,
  MESON_TAC[SUB_ADD; LT_ADD; LT_NZ]);;
let source_nat_wf_arithmetic_theorems = [
 "SOURCE_NAT_GCD_SYMMETRIC",SOURCE_NAT_GCD_SYMMETRIC;
 "SOURCE_NAT_GCD_ZERO_LEFT",SOURCE_NAT_GCD_ZERO_LEFT;
 "SOURCE_NAT_GCD_FIRST_STEP",SOURCE_NAT_GCD_FIRST_STEP;
 "SOURCE_NAT_DIV_SUB_STEP",SOURCE_NAT_DIV_SUB_STEP;
 "SOURCE_NAT_MOD_SUB_STEP",SOURCE_NAT_MOD_SUB_STEP;
 "SOURCE_NAT_SUB_DECREASES",SOURCE_NAT_SUB_DECREASES];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF ARITHMETIC VERIFIED] %s\n%!" name) source_nat_wf_arithmetic_theorems;;
