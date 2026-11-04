(* Arithmetic recurrences of the exact finite native bit evaluator. *)
open Source_nat_arithmetic;;
let SOURCE_NAT_MOD_BIT = prove
 (`!n. n MOD 2=if ODD n then 1 else 0`,
  GEN_TAC THEN REWRITE_TAC[MOD_2_CASES;GSYM NOT_ODD] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_NAT_LOW_HIGH = prove
 (`!n. n=n MOD 2+2*(n DIV 2)`,
  GEN_TAC THEN MP_TAC(SPECL [`n:num`;`2`] DIVISION) THEN
  CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[MULT_SYM;ADD_SYM]);;
let SOURCE_NAT_BITWISE_ZERO_LEFT = prove
 (`!f. (!y. f F y=F) ==> !b. source_natBitwise f 0 b=0`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `b=0` THEN ASM_REWRITE_TAC[SOURCE_NAT_BITWISE_ZERO] THEN
  MP_TAC(SPECL [`f:bool->bool->bool`;`0`;`b:num`] SOURCE_NAT_BITWISE_STEP) THEN
  ASM_SIMP_TAC[ODD;DIV_0;SOURCE_HALF_LT_POS;MULT_CLAUSES;ADD_CLAUSES]);;
let SOURCE_NAT_BITWISE_ID_LEFT = prove
 (`!f. (!y. f F y=y) ==> !b. source_natBitwise f 0 b=b`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `b=0` THEN ASM_REWRITE_TAC[SOURCE_NAT_BITWISE_ZERO] THEN
  MP_TAC(SPECL [`f:bool->bool->bool`;`0`;`b:num`] SOURCE_NAT_BITWISE_STEP) THEN
  ASM_SIMP_TAC[ODD;DIV_0;SOURCE_HALF_LT_POS;GSYM SOURCE_NAT_MOD_BIT;GSYM SOURCE_NAT_LOW_HIGH]);;
let SOURCE_NAT_BITS_ZERO_LEFT = prove
 (`!b. source_natLand 0 b=0 /\ source_natLor 0 b=b /\ source_natLxor 0 b=b`,
  REWRITE_TAC[SOURCE_NAT_LAND;SOURCE_NAT_LOR;SOURCE_NAT_LXOR] THEN
  MESON_TAC[BETA_RULE(SPEC `\x y. x /\ y` SOURCE_NAT_BITWISE_ZERO_LEFT);
    BETA_RULE(SPEC `\x y. x \/ y` SOURCE_NAT_BITWISE_ID_LEFT);
    BETA_RULE(SPEC `\x y. ~(x <=> y)` SOURCE_NAT_BITWISE_ID_LEFT)]);;
let source_nat_bit_recurrence_tac f =
 REPEAT GEN_TAC THEN ASM_CASES_TAC `a=0 /\ b=0` THENL
  [ASM_REWRITE_TAC[SOURCE_NAT_BITWISE_ZERO;DIV_0;MOD_0;MULT_CLAUSES;ADD_CLAUSES;SUB_0];
   MP_TAC(SPECL [f;`a:num`;`b:num`] SOURCE_NAT_BITWISE_STEP) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SOURCE_NAT_MOD_BIT] THEN
   ASM_CASES_TAC `ODD a` THEN ASM_CASES_TAC `ODD b` THEN ASM_REWRITE_TAC[] THEN
   CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ADD_SYM]];;
let SOURCE_NAT_LAND_RECURRENCE = prove
 (`!a b. source_natLand a b=2*source_natLand(a DIV 2)(b DIV 2)+(a MOD 2)*(b MOD 2)`,
  REWRITE_TAC[SOURCE_NAT_LAND] THEN source_nat_bit_recurrence_tac `\x y. x /\ y`);;
let SOURCE_NAT_LOR_RECURRENCE = prove
 (`!a b. source_natLor a b=2*source_natLor(a DIV 2)(b DIV 2)+((a MOD 2+b MOD 2)-(a MOD 2)*(b MOD 2))`,
  REWRITE_TAC[SOURCE_NAT_LOR] THEN source_nat_bit_recurrence_tac `\x y. x \/ y`);;
let SOURCE_NAT_LXOR_RECURRENCE = prove
 (`!a b. source_natLxor a b=2*source_natLxor(a DIV 2)(b DIV 2)+((a MOD 2+b MOD 2) MOD 2)`,
  REWRITE_TAC[SOURCE_NAT_LXOR] THEN source_nat_bit_recurrence_tac `\x y. ~(x <=> y)`);;
let source_nat_bit_recurrence_theorems = [
 "SOURCE_NAT_MOD_BIT",SOURCE_NAT_MOD_BIT;
 "SOURCE_NAT_LOW_HIGH",SOURCE_NAT_LOW_HIGH;
 "SOURCE_NAT_BITWISE_ZERO_LEFT",SOURCE_NAT_BITWISE_ZERO_LEFT;
 "SOURCE_NAT_BITWISE_ID_LEFT",SOURCE_NAT_BITWISE_ID_LEFT;
 "SOURCE_NAT_BITS_ZERO_LEFT",SOURCE_NAT_BITS_ZERO_LEFT;
 "SOURCE_NAT_LAND_RECURRENCE",SOURCE_NAT_LAND_RECURRENCE;
 "SOURCE_NAT_LOR_RECURRENCE",SOURCE_NAT_LOR_RECURRENCE;
 "SOURCE_NAT_LXOR_RECURRENCE",SOURCE_NAT_LXOR_RECURRENCE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT BIT RECURRENCE VERIFIED] %s\n%!" name) source_nat_bit_recurrence_theorems;;
