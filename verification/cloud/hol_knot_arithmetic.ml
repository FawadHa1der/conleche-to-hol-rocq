(* Natural-number facts for the knot sources. Only uses Hol_fast theorems
   and proof-producing tactics. This is not a general arithmetic decision
   procedure. HOL parses subtraction more tightly than addition, so sums
   being subtracted from are explicitly bracketed throughout. *)
open Hol_fast;;

let LT_SUC_REFL = prove
 (`!n. n < SUC n`, REWRITE_TAC[LT_SUC_LE; LE_REFL]);;

(* Row 69. *)
let knot_difference = prove
 (`!m n. m <= n ==> n = m + (n - m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN MATCH_MP_TAC SUB_ADD THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* A summand of a fuel budget is bounded by the total, independently of
   the association of the additions. Each descent applies LE_TRANS. *)
let knot_summand x =
  let rec go t =
    if aconv x t then SPEC x LE_REFL else
    let a,b = dest_binary "+" t in
    try MATCH_MP LE_TRANS (CONJ (go a) (SPECL [a;b] LE_ADD))
    with Failure _ -> MATCH_MP LE_TRANS (CONJ (go b) (SPECL [a;b] LE_ADDR)) in
  go;;

(* All cases here have no hypotheses. PART_MATCH only specializes a proved
   statement to the requested conclusion. It never changes the input term. *)
let ARITH_RULE =
  let move = prove
    (`!m n. m + SUC n = SUC m + n`, REWRITE_TAC[ADD_CLAUSES]) in
  let rules = [
    ONE; GSYM ADD1; SUB_REFL; LT_SUC_REFL; LET_ANTISYM; ADD_SUB2; move;
    knot_difference;
    prove (`!m n. ~(m <= n) ==> m = n + (m - n)`,
           REWRITE_TAC[NOT_LE] THEN REPEAT STRIP_TAC THEN
           MATCH_MP_TAC knot_difference THEN MATCH_MP_TAC LT_IMP_LE THEN
           FIRST_ASSUM ACCEPT_TAC);
    (* Row 72. The unparenthesized d+1-1-d=0 is false in HOL. *)
    prove (`!d i. d <= i /\ i < d + 1 <=> i = d`,
           REWRITE_TAC[GSYM ADD1; LT_SUC_LE; LE_ANTISYM] THEN
           MATCH_ACCEPT_TAC EQ_SYM_EQ);
    prove (`!d. (d + 1) - 1 - d = 0`, REWRITE_TAC[ADD_SUB; SUB_REFL]);
    (* Rows 74, 75, 85. *)
    prove (`!v c. v <= c ==> ~(c < v)`, REWRITE_TAC[NOT_LT]);
    prove (`!v. v < v + 1`, REWRITE_TAC[GSYM ADD1; LT_SUC_REFL]);
    prove (`!c v. c < v ==> c < v + 1`,
           REWRITE_TAC[GSYM ADD1; LT_SUC_LE] THEN MATCH_ACCEPT_TAC LT_IMP_LE);
    prove (`!n. ~(SUC n <= 0)`, REWRITE_TAC[LE_SUC_LT; LT]);
    (* Rows 103–110. *)
    prove (`!i d. i < d ==> i < SUC d /\ ~(i = d) /\ ~(d < i)`,
           REWRITE_TAC[LT_SUC_LE; NOT_LT; LT_LE] THEN CONV_TAC TAUT);
    prove (`!d j. ~(SUC d + j < d)`,
           REWRITE_TAC[NOT_LT; ADD_CLAUSES; LE; LE_ADD]);
    prove (`!d j. ~(SUC d + j < SUC d)`, REWRITE_TAC[NOT_LT; LE_ADD]);
    prove (`!d j. (SUC d + j) - d = SUC j`,
           REWRITE_TAC[GSYM move; ADD_SUB2]);
    prove (`!d x. d < x ==> ~(x = d)`,
           REPEAT GEN_TAC THEN DISCH_TAC THEN CONV_TAC(RAND_CONV SYM_CONV) THEN
           MATCH_MP_TAC LT_IMP_NE THEN FIRST_ASSUM ACCEPT_TAC);
    prove (`2 = SUC(SUC 0)`, REWRITE_TAC[TWO; ONE])
  ] in
  fun tm ->
    let th =
      if is_binary "<=" tm then
        let x,t = dest_binary "<=" tm in knot_summand x t
      else tryfind (fun rule -> PART_MATCH I rule tm) rules in
    if hyp th <> [] || not (aconv (concl th) tm)
    then failwith "ARITH_RULE: unsupported knot fact" else th;;

(* Push count (75), length bound (77) and two successive cutoffs (103).
   NO_TAC prevents a successful return with residual subgoals. *)
let ARITH_TAC : tactic =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ONE; ADD_CLAUSES; SUB; LE_SUC_LT] THEN
  MATCH_ACCEPT_TAC LT_IMP_LE THEN NO_TAC;;

(* For the successor step of abstractRange, the new range contains the
   previous range plus exactly its upper endpoint. *)
let knot_guard = prove
 (`!d i k. d <= i /\ i < d + SUC k <=> i = d + k \/ d <= i /\ i < d + k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ADD_SUC; LT] THEN
  ASM_CASES_TAC `i = d + k` THEN ASM_REWRITE_TAC[LE_ADD]);;

let knot_offset = prove
 (`!c n i. i < n ==> c + (n - i) = SUC c + (n - 1 - i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LT_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST1_TAC) THEN
  REWRITE_TAC[ADD_SUB2] THEN REWRITE_TAC[ADD_CLAUSES; SUC_SUB1; ADD_SUB2]);;

let knot_guard_contradiction : tactic =
  let rec numeric tm =
    if is_neg tm then numeric (dest_neg tm)
    else if is_conj tm then numeric (lhand tm) && numeric (rand tm)
    else is_binary "<" tm || is_binary "<=" tm ||
         (is_eq tm && type_of (lhs tm) = `:num`) in
  ASSUM_LIST (fun ths ->
    let facts = map (PURE_REWRITE_RULE[knot_guard])
                    (filter (numeric o concl) ths) in
    let th = end_itlist CONJ facts in
    CONTR_TAC (MP (TAUT (mk_imp(concl th,`F`))) th));;

let ASM_ARITH_TAC : tactic =
  (* Rows 77 and 103. *)
  let cutoff = prove
    (`!m n. (SUC m - n) - 1 = m - n`, REWRITE_TAC[ONE; SUB; SUB_PRESUC]) in
  let beyond = prove
    (`!i d. ~(i < d) /\ ~(i = d) ==> i = SUC d + (i - SUC d)`,
     REWRITE_TAC[NOT_LT] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC knot_difference THEN
     REWRITE_TAC[LE_SUC_LT; LT_LE] THEN ASM_REWRITE_TAC[] THEN
     CONV_TAC(RAND_CONV SYM_CONV) THEN ASM_REWRITE_TAC[]) in
  let after_drop = prove
    (`!d j n. ~(j < n) ==> d < (SUC d + j) - n`,
     REWRITE_TAC[NOT_LT; LE_EXISTS] THEN REPEAT GEN_TAC THEN
     DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST1_TAC) THEN
     ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[GSYM ADD_ASSOC; ADD_SUB2] THEN
     REWRITE_TAC[ADD_CLAUSES; LT_SUC_LE; LE_ADDR]) in
  FIRST [ARITH_TAC;
         ASM_REWRITE_TAC[cutoff; SUB_EQ_0; LE_SUC_LT; ADD_SUC; SUC_SUB1;
                         SUB_REFL; ADD_0] THEN NO_TAC;
         MATCH_MP_TAC beyond THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         MATCH_MP_TAC after_drop THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         REWRITE_TAC[ADD_SUC; SUC_SUB1] THEN MATCH_MP_TAC knot_offset THEN
           ASM_REWRITE_TAC[] THEN NO_TAC;
         knot_guard_contradiction];;
