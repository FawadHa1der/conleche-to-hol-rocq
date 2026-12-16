(* Arithmetic used by the actual cached installer sources. Each clause
   supplies a proof of the exact requested term. No kernel extensions. *)
open Hol_fast;;

let ASM_ARITH_TAC : tactic =
  ASM_REWRITE_TAC[LE_SUC_LT] THEN NO_TAC;;

let ARITH_RULE =
  let rules = [
    prove (`!i n base. i < n ==> base + i < base + n`,
           REWRITE_TAC[LT_ADD_LCANCEL]);
    LTE_TRANS;
    prove (`!i d. i < d ==> ~(i = d) /\ ~(d < i)`,
           REWRITE_TAC[NOT_LT; LT_LE] THEN CONV_TAC TAUT);
    LE_0;
    prove (`2 <= 4`, CONV_TAC NUM_REDUCE_CONV);
    prove (`!n. n <= SUC n`, REWRITE_TAC[LE; LE_REFL])
  ] in
  fun tm ->
    let th = try tryfind (fun r -> PART_MATCH I r tm) rules
             with Failure _ -> Hol_knot_arithmetic.ARITH_RULE tm in
    if hyp th <> [] || not (aconv (concl th) tm)
    then failwith "installer arithmetic mismatch" else th;;
