(* Only the arithmetic subgoals of rows 1381, 1390 and 1391.
   Every tactic below must solve its goal completely. *)
open Hol_fast;;

let ARITH_RULE =
  let rules = [
    prove (`!c v k. c < v ==> c < v + k`,
           REPEAT STRIP_TAC THEN MATCH_MP_TAC LTE_TRANS THEN
           EXISTS_TAC `v:num` THEN ASM_REWRITE_TAC[LE_ADD]);
    prove (`!v. v < v + 1`, REWRITE_TAC[GSYM ADD1; LT_SUC_LE; LE_REFL])
  ] in
  fun tm ->
    let th = tryfind (fun r -> PART_MATCH I r tm) rules in
    if hyp th <> [] || not (aconv (concl th) tm)
    then failwith "byte pipeline arithmetic mismatch" else th;;

let ARITH_TAC : tactic =
  FIRST [REWRITE_TAC[ADD_SUC; LT_SUC_LE; LE_ADD] THEN NO_TAC;
         REPEAT GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES; GSYM NOT_LT] THEN CONV_TAC TAUT];;

let ASM_ARITH_TAC : tactic =
  let rules = [
    prove (`!c v. ~(c = v) ==> (c < v+1 <=> c < v)`,
           REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ADD1; LT_SUC_LE; LE_LT] THEN CONV_TAC TAUT);
    prove (`!v c n. v+1 <= c /\ c < (v+1)+n ==> v <= c /\ c < v+SUC n`,
           REPEAT GEN_TAC THEN
           REWRITE_TAC[GSYM ADD1; ADD_CLAUSES; LE_SUC_LT; LT_SUC_LE] THEN
           REWRITE_TAC[LE_LT] THEN CONV_TAC TAUT);
    prove (`!v c n. v <= c /\ c < v+SUC n /\ ~(c=v) ==> v+1 <= c /\ c < (v+1)+n`,
           REPEAT GEN_TAC THEN MP_TAC (ISPECL [`v:num`;`c:num`] EQ_SYM_EQ) THEN
           REWRITE_TAC[GSYM ADD1; ADD_CLAUSES; LE_SUC_LT; LT_SUC_LE] THEN
           REWRITE_TAC[LT_LE] THEN CONV_TAC TAUT);
    prove (`!c v n. v <= c /\ c < v+n ==> ~(c<v) /\ c < v+n`,
           REWRITE_TAC[NOT_LT]);
    prove (`!c v n. ~(v <= c /\ c < v+n) ==> (c < v+n <=> c < v)`,
           REPEAT GEN_TAC THEN MP_TAC (ARITH_RULE `c<v ==> c<v+n`) THEN
           REWRITE_TAC[GSYM NOT_LT] THEN CONV_TAC TAUT)
  ] in
  FIRST (map (fun rule -> MATCH_MP_TAC rule THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[] THEN NO_TAC]) rules);;
