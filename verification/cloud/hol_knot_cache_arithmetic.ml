(* Additional natural number facts for the finite cache capacity proof.
   This unit adds no constants. All returned theorems are checked against
   the caller's exact quotation. *)
open Hol_fast;;

let MAX_LE = prove
 (`!m n k. MAX m n <= k <=> m <= k /\ n <= k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAX] THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[LE_TRANS; LE_CASES]);;

let ARITH_RULE =
  let facts = [
    prove (`!i d. SUC i <= d ==> i < d`, REWRITE_TAC[LE_SUC_LT]);
    prove (`!b d. PRE b <= d ==> b <= SUC d`,
           INDUCT_TAC THEN REWRITE_TAC[PRE; LE_SUC; LE_0]);
    prove (`!n cap. n < cap ==> SUC n <= cap`, REWRITE_TAC[LE_SUC_LT]);
    LT_IMP_LE;
    prove (`1 <= 32000000`, CONV_TAC NUM_REDUCE_CONV)
  ] in
  fun tm ->
    let th = try tryfind (fun r -> PART_MATCH I r tm) facts
             with Failure _ -> Hol_knot_arithmetic.ARITH_RULE tm in
    if hyp th <> [] || not (aconv (concl th) tm)
    then failwith "cache arithmetic mismatch" else th;;
