(* Exact upstream byte-template False recognition bridge in HOL Light
   (`ConLeche/Accepts.lean` and `ConLeche/Verify/Frontend/FileFalse.lean`).

   Connects the verbatim 4-line UTF-8 template `upstreamJsonWithTheoremFalse`
   (with arbitrary raw byte prefixes, separators, suffix, and theorem name) to
   `full_chunksHaveFalseRecords`. *)
open Con_leche;;
open Scan;;
open Export_c;;
open Full_false;;

let line_nameStr = new_definition
  `line_nameStr k name = APPEND tpl_in (APPEND (natToAscii k) (APPEND tpl_strPre0 (APPEND name tpl_quoteClose)))`;;

let upstreamJsonWithTheoremFalse = new_definition
  `upstreamJsonWithTheoremFalse chunks <=>
   ?before b1 b2 b3 after name i j k v.
     concatBytes chunks =
       APPEND before (CONS 10
       (APPEND (line_nameFalse i) (CONS 10
       (APPEND b1 (CONS 10
       (APPEND (line_constFalse j i) (CONS 10
       (APPEND b2 (CONS 10
       (APPEND (line_nameStr k name) (CONS 10
       (APPEND b3 (CONS 10
       (APPEND (line_thm k j v) (CONS 10 after)))))))))))))))`;;

(* ------------------------------------------------------------------------- *)
(* 1. Newline splitting over arbitrary raw byte prefixes                     *)
(* ------------------------------------------------------------------------- *)

let SPLITLINES_GO_APPEND_NL = prove
 (`!a cur b.
     splitLines_go (APPEND a (CONS 10 b)) cur =
     APPEND (splitLines_go a cur) (splitLines b)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[APPEND; splitLines_go; splitLines];
    REPEAT GEN_TAC THEN REWRITE_TAC[APPEND; splitLines_go] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[APPEND]]);;

let SPLITLINES_APPEND_NL = prove
 (`!a b. splitLines (APPEND a (CONS 10 b)) = APPEND (splitLines a) (splitLines b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[splitLines; SPLITLINES_GO_APPEND_NL] THEN
  REWRITE_TAC[GSYM splitLines]);;

(* ------------------------------------------------------------------------- *)
(* 2. Small arithmetic helpers (hol_fast arith/calc_num only)                *)
(* ------------------------------------------------------------------------- *)

let LT_SUC_REFL = prove
 (`!n. n < SUC n`,
  REWRITE_TAC[LT_SUC_LE; LE_REFL]);;

let LT_SUC_CHAIN = prove
 (`!k n. n < SUC (k + n)`,
  REWRITE_TAC[LT_SUC_LE; LE_ADDR]);;

let LT_ADD_POS_LEFT = prove
 (`!a b. 0 < a ==> b < a + b`,
  INDUCT_TAC THEN REWRITE_TAC[LT_REFL; ADD_CLAUSES; LT_SUC_CHAIN]);;

let LT_ADD_POS_RIGHT = prove
 (`!a b. 0 < a ==> b < b + a`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
  MATCH_MP_TAC LT_ADD_POS_LEFT THEN ASM_REWRITE_TAC[]);;

let LE_ADD_LEFT = prove
 (`!a b c. b <= c ==> b <= a + c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `c:num` THEN
  ASM_REWRITE_TAC[LE_ADDR]);;

let LE_SUC_RIGHT = prove
 (`!a b. a <= b ==> a <= SUC b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LE] THEN DISJ2_TAC THEN ASM_REWRITE_TAC[]);;

let LE_SUC_ADD_POS = prove
 (`!a b c. 0 < a /\ b <= c ==> SUC b <= a + c`,
  INDUCT_TAC THEN REWRITE_TAC[LT_REFL; ADD_CLAUSES; LE_SUC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_ADD_LEFT THEN ASM_REWRITE_TAC[]);;

let LENGTH_CONS_LT = prove
 (`!x l. LENGTH l < LENGTH (CONS x l)`,
  REWRITE_TAC[LENGTH; LT_SUC_REFL]);;

let SCAN_DIGIT_NE_BELOW48 = prove
 (`!d c. scan_digit d /\ c < 48 ==> ~(d = c)`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `scan_digit d` THEN
  ASM_REWRITE_TAC[scan_digit] THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN
  ASM_MESON_TAC[NOT_LE]);;

let SCAN_DIGIT_NE_ABOVE57 = prove
 (`!d c. scan_digit d /\ 57 < c ==> ~(d = c)`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `scan_digit d` THEN
  ASM_REWRITE_TAC[scan_digit] THEN DISCH_THEN (MP_TAC o CONJUNCT2) THEN
  ASM_MESON_TAC[NOT_LE]);;

let SCAN_DIGIT_DISJOINT = prove
 (`!d. scan_digit d ==> ~scan_ws d /\ ~(d = 93) /\ ~(d = 44)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[scan_ws; DE_MORGAN_THM] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SCAN_DIGIT_NE_BELOW48 THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC SCAN_DIGIT_NE_BELOW48 THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC SCAN_DIGIT_NE_BELOW48 THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC SCAN_DIGIT_NE_ABOVE57 THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC SCAN_DIGIT_NE_BELOW48 THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* 3. Decimal ASCII encoding vs. Scan.scan_num                               *)
(* ------------------------------------------------------------------------- *)

let SCAN_DIGIT_EQ_ISDIGIT = prove
 (`!c. scan_digit c <=> isDigit c`,
  REWRITE_TAC[scan_digit; isDigit]);;

let SCAN_DIGITS_EQ_DIGITSVAL_GO = prove
 (`!ds acc. scan_digits ds acc = digitsVal_go acc ds`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[scan_digits; digitsVal_go];
    REPEAT GEN_TAC THEN REWRITE_TAC[scan_digits; digitsVal_go] THEN
    SUBGOAL_THEN `10 * acc = acc * 10` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_SYM]; ASM_REWRITE_TAC[]]]);;

let SCAN_TAKE_ALLDIGITS = prove
 (`!ds c rest. allDigits ds /\ ~scan_digit c ==>
     scan_take scan_digit (APPEND ds (CONS c rest)) = ds`,
  REWRITE_TAC[SCAN_DIGIT_EQ_ISDIGIT] THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[allDigits; APPEND; scan_take; SCAN_DIGIT_EQ_ISDIGIT] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let SCAN_DROP_ALLDIGITS = prove
 (`!ds c rest. allDigits ds /\ ~scan_digit c ==>
     scan_drop scan_digit (APPEND ds (CONS c rest)) = CONS c rest`,
  REWRITE_TAC[SCAN_DIGIT_EQ_ISDIGIT] THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[allDigits; APPEND; scan_drop; SCAN_DIGIT_EQ_ISDIGIT] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let INCREVDIGITS_NONEMPTY = prove
 (`!ds. ~(incRevDigits ds = [])`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[incRevDigits; NOT_CONS_NIL] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NOT_CONS_NIL]);;

let INCREVDIGITS_LAST_NZ = prove
 (`!ds. (ds = [0] \/ ~(LAST ds = 0)) /\ ~(ds = []) ==> ~(LAST (incRevDigits ds) = 0)`,
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`h:num`; `t:num list`] THEN DISCH_TAC THEN
    REWRITE_TAC[incRevDigits; NOT_CONS_NIL] THEN
    DISJ_CASES_TAC (ISPEC `t:num list` list_CASES) THENL
     [ASM_REWRITE_TAC[incRevDigits] THEN DISCH_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[LAST; NOT_CONS_NIL; ARITH_EQ; NOT_SUC];
      POP_ASSUM (X_CHOOSE_THEN `h2:num` (X_CHOOSE_THEN `t2:num list` SUBST_ALL_TAC)) THEN
      REWRITE_TAC[injectivity "list"; distinctness "list"; LAST; NOT_CONS_NIL] THEN
      DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[LAST; INCREVDIGITS_NONEMPTY; NOT_CONS_NIL] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LAST; NOT_CONS_NIL]]]);;

let TOREVDIGITS_CANONICAL = prove
 (`!n. ~(toRevDigits n = []) /\ (toRevDigits n = [0] \/ ~(LAST (toRevDigits n) = 0))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[toRevDigits; NOT_CONS_NIL];
    REWRITE_TAC[toRevDigits; INCREVDIGITS_NONEMPTY] THEN
    DISJ2_TAC THEN MATCH_MP_TAC INCREVDIGITS_LAST_NZ THEN ASM_REWRITE_TAC[]]);;

let HD_REVERSE_EQ_LAST = prove
 (`!l. ~(l = []) ==> HD (REVERSE l) = LAST l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[REVERSE; LAST] THEN
  DISCH_TAC THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[REVERSE; APPEND; HD];
    ASM_SIMP_TAC[HD_APPEND; REVERSE_EQ_NIL]]);;

let HD_MAP_NONEMPTY = prove
 (`!f l. ~(l = []) ==> HD (MAP f l) = f (HD l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; HD]);;

let NATTOASCII_NO_LEADING_ZERO = prove
 (`!n. ~(HD (natToAscii n) = 48 /\ ~(LENGTH (natToAscii n) = 1))`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPEC `n:num` TOREVDIGITS_CANONICAL) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
   [UNDISCH_TAC `~(LENGTH (natToAscii n) = 1)` THEN
    ASM_REWRITE_TAC[natToAscii; REVERSE; APPEND; MAP; LENGTH; ONE];
    UNDISCH_TAC `HD (natToAscii n) = 48` THEN
    REWRITE_TAC[natToAscii] THEN
    SUBGOAL_THEN `~(REVERSE (toRevDigits n) = [])` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REVERSE_EQ_NIL]; ALL_TAC] THEN
    ASM_SIMP_TAC[HD_MAP_NONEMPTY; HD_REVERSE_EQ_LAST] THEN
    REWRITE_TAC[EQ_ADD_LCANCEL_0] THEN ASM_REWRITE_TAC[]]);;

let NATTOASCII_LENGTH_POS = prove
 (`!n. 0 < LENGTH (natToAscii n)`,
  GEN_TAC THEN MP_TAC (SPEC `n:num` NATTOASCII_NONEMPTY) THEN
  STRUCT_CASES_TAC (ISPEC `natToAscii n` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL; LENGTH; LT_0]);;

let NATTOASCII_HEAD_DIGIT = prove
 (`!n rest. ?d tail. APPEND (natToAscii n) rest = CONS d tail /\ scan_digit d`,
  REPEAT GEN_TAC THEN
  MP_TAC (SPEC `n:num` NATTOASCII_NONEMPTY) THEN
  MP_TAC (SPEC `n:num` ALLDIGITS_NATTOASCII) THEN
  STRUCT_CASES_TAC (ISPEC `natToAscii n` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL; allDigits; APPEND; SCAN_DIGIT_EQ_ISDIGIT] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`h:num`; `APPEND (t:num list) rest`] THEN ASM_REWRITE_TAC[]);;

let SCAN_NUM_NATTOASCII = prove
 (`!n c rest. ~scan_digit c ==>
     scan_num (APPEND (natToAscii n) (CONS c rest)) = SOME (n, CONS c rest)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[scan_num; LET_DEF; LET_END_DEF] THEN
  ASM_SIMP_TAC[SCAN_TAKE_ALLDIGITS; SCAN_DROP_ALLDIGITS; ALLDIGITS_NATTOASCII] THEN
  REWRITE_TAC[NATTOASCII_NONEMPTY; NATTOASCII_NO_LEADING_ZERO; SCAN_DIGITS_EQ_DIGITSVAL_GO] THEN
  REWRITE_TAC[GSYM digitsVal; DIGITSVAL_NATTOASCII]);;

let SCAN_NAT_NATTOASCII = prove
 (`!n c rest. ~scan_digit c ==>
     scan_nat (APPEND (natToAscii n) (CONS c rest)) = ScanOK (ScanNat n) (CONS c rest)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[scan_nat; SCAN_NUM_NATTOASCII]);;

(* ------------------------------------------------------------------------- *)
(* 4. Scanning the three significant template lines with Scan.scan_record    *)
(* ------------------------------------------------------------------------- *)

(* Deterministic length-drop solver: strictly shrinks RHS, guaranteed to terminate. *)
let solve_len_lt_tac =
  REWRITE_TAC[LENGTH_APPEND; LENGTH; ADD_CLAUSES; GSYM ADD_ASSOC; LT_SUC_LE; LE_SUC] THEN
  REPEAT (FIRST
   [MATCH_ACCEPT_TAC LE_REFL;
    MATCH_ACCEPT_TAC LE_ADDR;
    MATCH_ACCEPT_TAC LE_0;
    MATCH_MP_TAC LE_SUC_ADD_POS THEN CONJ_TAC THENL
     [MATCH_ACCEPT_TAC NATTOASCII_LENGTH_POS; ALL_TAC];
    MATCH_MP_TAC LE_SUC_RIGHT;
    MATCH_MP_TAC LE_ADD_LEFT]) THEN
  REWRITE_TAC[LE_REFL; LE_ADDR; LE_0];;

let length_cond_tac =
  COND_CASES_TAC THENL
   [ALL_TAC;
    POP_ASSUM MP_TAC THEN MATCH_MP_TAC (TAUT `p ==> (~p ==> q)`) THEN
    solve_len_lt_tac];;

let rec repeat_n n tac =
  if n <= 0 then ALL_TAC else tac THEN repeat_n (n - 1) tac;;

let prove_scan_key_lit s =
  let codes = List.init (String.length s) (fun i -> Char.code s.[i]) in
  let key_tm = mk_flist (List.map mk_small_numeral codes) in
  let inp_tm = List.fold_right (fun c acc -> mk_comb (mk_comb (`CONS:num->num list->num list`, mk_small_numeral c), acc))
    (codes @ [34]) `rest:num list` in
  let goal = mk_forall (`rest:num list`,
    mk_eq (mk_comb (`scan_key`, inp_tm),
           list_mk_comb (`ScanOK:num list->num list->(num list)scan_result`, [key_tm; `rest:num list`]))) in
  prove (goal,
    GEN_TAC THEN REWRITE_TAC[scan_key] THEN
    repeat_n (String.length s + 1)
      (ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
       REWRITE_TAC[scan_key_step; LENGTH; REVERSE; APPEND; ARITH; ARITH_EQ; LT_SUC_REFL; LT_SUC_CHAIN]) THEN
    REWRITE_TAC[REVERSE; APPEND]);;

let SCAN_BODY_FALSE = prove
 (`!rest. scan_body (CONS 70 (CONS 97 (CONS 108 (CONS 115 (CONS 101 (CONS 34 rest)))))) =
          ScanOK [70;97;108;115;101] rest`,
  GEN_TAC THEN REWRITE_TAC[scan_body] THEN
  repeat_n 6
    (ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
     REWRITE_TAC[scan_body_step; LENGTH; REVERSE; APPEND; ARITH; ARITH_EQ; LT_SUC_REFL]) THEN
  REWRITE_TAC[REVERSE; APPEND]);;

let SCAN_STRING_FALSE = prove
 (`!rest. scan_string (CONS 34 (CONS 70 (CONS 97 (CONS 108 (CONS 115 (CONS 101 (CONS 34 rest))))))) =
          ScanOK (ScanStr [70;97;108;115;101]) rest`,
  GEN_TAC THEN REWRITE_TAC[scan_string; SCAN_BODY_FALSE; MEM; ARITH_EQ; scan_utf8_valid; scan_utf8] THEN
  repeat_n 6
    (ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
     REWRITE_TAC[scan_utf8_step; LENGTH; REVERSE; APPEND; ARITH; ARITH_EQ; LT_SUC_REFL]) THEN
  REWRITE_TAC[REVERSE; APPEND]);;

let SCAN_KEY_IN = prove_scan_key_lit "in";;
let SCAN_KEY_STR = prove_scan_key_lit "str";;
let SCAN_KEY_PRE = prove_scan_key_lit "pre";;
let SCAN_KEY_IE = prove_scan_key_lit "ie";;
let SCAN_KEY_CONST = prove_scan_key_lit "const";;
let SCAN_KEY_NAME = prove_scan_key_lit "name";;
let SCAN_KEY_US = prove_scan_key_lit "us";;
let SCAN_KEY_THM = prove_scan_key_lit "thm";;
let SCAN_KEY_ALL = prove_scan_key_lit "all";;
let SCAN_KEY_LEVELPARAMS = prove_scan_key_lit "levelParams";;
let SCAN_KEY_TYPE = prove_scan_key_lit "type";;
let SCAN_KEY_VALUE = prove_scan_key_lit "value";;

let SCAN_DROP_WS_NATTOASCII = prove
 (`!n rest. scan_drop scan_ws (APPEND (natToAscii n) rest) = APPEND (natToAscii n) rest`,
  REPEAT GEN_TAC THEN
  MP_TAC (SPECL [`n:num`; `rest:num list`] NATTOASCII_HEAD_DIGIT) THEN
  DISCH_THEN (X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `tail:num list` STRIP_ASSUME_TAC)) THEN
  MP_TAC (SPEC `d:num` SCAN_DIGIT_DISJOINT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[scan_drop]);;

let SCAN_KEY_LITS =
  [SCAN_KEY_IN; SCAN_KEY_STR; SCAN_KEY_PRE; SCAN_KEY_IE; SCAN_KEY_CONST;
   SCAN_KEY_NAME; SCAN_KEY_US; SCAN_KEY_THM; SCAN_KEY_ALL;
   SCAN_KEY_LEVELPARAMS; SCAN_KEY_TYPE; SCAN_KEY_VALUE;
   SCAN_DROP_WS_NATTOASCII; scan_lookup; LET_DEF; LET_END_DEF; FST; SND; NOT_CONS_NIL;
   injectivity "list"; distinctness "list"; distinctness "option"];;

let NOT_SCAN_DIGIT_44 = prove (`~scan_digit 44`, REWRITE_TAC[scan_digit] THEN CONV_TAC NUM_REDUCE_CONV);;
let NOT_SCAN_DIGIT_93 = prove (`~scan_digit 93`, REWRITE_TAC[scan_digit] THEN CONV_TAC NUM_REDUCE_CONV);;
let NOT_SCAN_DIGIT_125 = prove (`~scan_digit 125`, REWRITE_TAC[scan_digit] THEN CONV_TAC NUM_REDUCE_CONV);;

let SCAN_NUM_44 = MATCH_MP SCAN_NUM_NATTOASCII NOT_SCAN_DIGIT_44;;
let SCAN_NAT_44 = MATCH_MP SCAN_NAT_NATTOASCII NOT_SCAN_DIGIT_44;;
let SCAN_NAT_93 = MATCH_MP SCAN_NAT_NATTOASCII NOT_SCAN_DIGIT_93;;
let SCAN_NAT_125 = MATCH_MP SCAN_NAT_NATTOASCII NOT_SCAN_DIGIT_125;;

let SCAN_NAT_0_44 = prove
 (`!rest. scan_nat (CONS 48 (CONS 44 rest)) = ScanOK (ScanNat 0) (CONS 44 rest)`,
  GEN_TAC THEN MP_TAC (SPECL [`0`; `rest:num list`] SCAN_NAT_44) THEN
  REWRITE_TAC[natToAscii; toRevDigits; REVERSE; APPEND; MAP; ADD_CLAUSES]);;

let SCAN_NAT_LIST_EMPTY = prove
 (`!rest. scan_nat_list (CONS 91 (CONS 93 rest)) = ScanOK (ScanList []) rest`,
  GEN_TAC THEN REWRITE_TAC[scan_nat_list; scan_list] THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC[scan_list_step; scan_ws; LENGTH; REVERSE; ARITH_EQ]);;

let SCAN_NAT_LIST_SINGLE = prove
 (`!k rest. scan_nat_list (CONS 91 (APPEND (natToAscii k) (CONS 93 rest))) =
            ScanOK (ScanList [ScanNat k]) rest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[scan_nat_list; scan_list] THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  MP_TAC (SPECL [`k:num`; `CONS 93 rest`] NATTOASCII_HEAD_DIGIT) THEN
  DISCH_THEN (X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `tail:num list` STRIP_ASSUME_TAC)) THEN
  MP_TAC (SPEC `d:num` SCAN_DIGIT_DISJOINT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[scan_list_step] THEN
  SUBGOAL_THEN `CONS d tail = APPEND (natToAscii k) (CONS 93 rest)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SCAN_NAT_93] THEN
  length_cond_tac THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC[scan_list_step; scan_ws; LENGTH; REVERSE; APPEND; ARITH_EQ]);;

let SCAN_STR_NAME_FALSE = prove
 (`!rest. scan_str_name
     (CONS 123 (CONS 34 (CONS 112 (CONS 114 (CONS 101 (CONS 34 (CONS 58 (CONS 48
     (CONS 44 (CONS 34 (CONS 115 (CONS 116 (CONS 114 (CONS 34 (CONS 58
     (CONS 34 (CONS 70 (CONS 97 (CONS 108 (CONS 115 (CONS 101 (CONS 34 (CONS 125 rest))))))))))))))))))))))) =
     ScanOK (ScanObject [(sk_pre, ScanNat 0); (sk_str, ScanStr [70;97;108;115;101])]) rest`,
  GEN_TAC THEN REWRITE_TAC[scan_str_name; scan_object] THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC([scan_obj_step; scan_ws; scan_colon; scan_drop; SCAN_NAT_0_44;
               scan_key_id; scan_keys; scan_lookup; sk_pre; sk_str; MEM; ARITH_EQ] @ SCAN_KEY_LITS) THEN
  length_cond_tac THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC[scan_obj_step; scan_ws; FST; SND; LENGTH; ARITH_EQ; LT_SUC_REFL] THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC([scan_obj_step; scan_ws; scan_colon; scan_drop; SCAN_STRING_FALSE;
               scan_key_id; scan_keys; scan_lookup; sk_pre; sk_str; MEM; ARITH_EQ] @ SCAN_KEY_LITS) THEN
  length_cond_tac THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC[scan_obj_step; scan_ws; FST; SND; ALL; MEM; REVERSE; APPEND; sk_pre; sk_str; ARITH_EQ; NOT_CONS_NIL]);;

let SCAN_RECORD_LINE_NAMEFALSE = prove
 (`!i. scan_record (line_nameFalse i) =
       ScanOK (FullIndexed sk_in i sk_str
         (ScanObject [(sk_pre, ScanNat 0); (sk_str, ScanStr [70;97;108;115;101])])) []`,
  GEN_TAC THEN REWRITE_TAC[scan_record; scan_line; line_nameFalse; tpl_in; tpl_strFalse;
                           tpl_strPre0; tpl_FalseClose; APPEND; GSYM APPEND_ASSOC;
                           scan_drop; scan_ws; ARITH_EQ] THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC([scan_line_step; scan_ws; scan_colon; scan_drop; scan_key_id; scan_keys;
               SCAN_NUM_44; sk_in; sk_il; sk_ie; MEM; ARITH_EQ] @ SCAN_KEY_LITS) THEN
  length_cond_tac THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC[scan_line_step; scan_ws; FST; SND; LENGTH; ARITH_EQ; LT_SUC_REFL] THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC([scan_line_step; scan_ws; scan_colon; scan_drop; scan_key_id; scan_keys;
               scan_lookup; scan_payloads; SCAN_STR_NAME_FALSE;
               sk_in; sk_il; sk_ie; sk_bvar; sk_sort; sk_succ; sk_param; sk_max; sk_imax;
               sk_str; MEM; ARITH_EQ] @ SCAN_KEY_LITS) THEN
  length_cond_tac THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC[scan_line_step; scan_ws; scan_line_finish; scan_drop; FST; SND;
              sk_in; sk_str; MEM; ARITH_EQ; distinctness "option"]);;

let SCAN_CONST_OBJ = prove
 (`!i rest. scan_const
     (CONS 123 (CONS 34 (CONS 110 (CONS 97 (CONS 109 (CONS 101 (CONS 34 (CONS 58
     (APPEND (natToAscii i) (CONS 44 (CONS 34 (CONS 117 (CONS 115 (CONS 34 (CONS 58
     (CONS 91 (CONS 93 (CONS 125 rest)))))))))))))))))) =
     ScanOK (ScanObject [(sk_name, ScanNat i); (sk_us, ScanList [])]) rest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[scan_const; scan_object] THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC([scan_obj_step; scan_ws; scan_colon; scan_drop; scan_key_id; scan_keys;
               scan_lookup; SCAN_NAT_44; sk_name; sk_us; MEM; ARITH_EQ] @ SCAN_KEY_LITS) THEN
  length_cond_tac THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC[scan_obj_step; scan_ws; FST; SND; LENGTH; ARITH_EQ; LT_SUC_REFL] THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC([scan_obj_step; scan_ws; scan_colon; scan_drop; scan_key_id; scan_keys;
               scan_lookup; SCAN_NAT_LIST_EMPTY; sk_name; sk_us; MEM; ARITH_EQ] @ SCAN_KEY_LITS) THEN
  length_cond_tac THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC[scan_obj_step; scan_ws; FST; SND; ALL; MEM; REVERSE; APPEND; sk_name; sk_us; ARITH_EQ; NOT_CONS_NIL]);;

let SCAN_RECORD_LINE_CONSTFALSE = prove
 (`!j i. scan_record (line_constFalse j i) =
       ScanOK (FullIndexed sk_ie j sk_const
         (ScanObject [(sk_name, ScanNat i); (sk_us, ScanList [])])) []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[scan_record; scan_line; line_constFalse; tpl_ie; tpl_constName;
                                  tpl_usNil; APPEND; GSYM APPEND_ASSOC; scan_drop; scan_ws; ARITH_EQ] THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC([scan_line_step; scan_ws; scan_colon; scan_drop; scan_key_id; scan_keys;
               SCAN_NUM_44; sk_in; sk_il; sk_ie; MEM; ARITH_EQ] @ SCAN_KEY_LITS) THEN
  length_cond_tac THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC[scan_line_step; scan_ws; FST; SND; LENGTH; ARITH_EQ; LT_SUC_REFL] THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC([scan_line_step; scan_ws; scan_colon; scan_drop; scan_key_id; scan_keys;
               scan_lookup; scan_payloads; SCAN_CONST_OBJ;
               sk_in; sk_il; sk_ie; sk_bvar; sk_sort; sk_succ; sk_param; sk_max; sk_imax;
               sk_str; sk_num; sk_app; sk_lam; sk_forallE; sk_letE; sk_const;
               MEM; ARITH_EQ] @ SCAN_KEY_LITS) THEN
  length_cond_tac THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC[scan_line_step; scan_ws; scan_line_finish; scan_drop; FST; SND;
              sk_ie; sk_const; MEM; ARITH_EQ; distinctness "option"]);;

let SCAN_THM_OBJ = prove
 (`!k j v rest. scan_thm
     (CONS 123 (CONS 34 (CONS 97 (CONS 108 (CONS 108 (CONS 34 (CONS 58 (CONS 91
     (APPEND (natToAscii k) (CONS 93 (CONS 44 (CONS 34 (CONS 108 (CONS 101 (CONS 118
     (CONS 101 (CONS 108 (CONS 80 (CONS 97 (CONS 114 (CONS 97 (CONS 109 (CONS 115
     (CONS 34 (CONS 58 (CONS 91 (CONS 93 (CONS 44 (CONS 34 (CONS 110 (CONS 97 (CONS 109
     (CONS 101 (CONS 34 (CONS 58 (APPEND (natToAscii k) (CONS 44 (CONS 34 (CONS 116
     (CONS 121 (CONS 112 (CONS 101 (CONS 34 (CONS 58 (APPEND (natToAscii j)
     (CONS 44 (CONS 34 (CONS 118 (CONS 97 (CONS 108 (CONS 117 (CONS 101 (CONS 34
     (CONS 58 (APPEND (natToAscii v) (CONS 125 rest)))))))))))))))))))))))))))))))))))))))))))))))))))))))) =
     ScanOK (ScanObject
       [(sk_all, ScanList [ScanNat k]); (sk_levelParams, ScanList []);
        (sk_name, ScanNat k); (sk_type, ScanNat j); (sk_value, ScanNat v)]) rest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[scan_thm; scan_object] THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC([scan_obj_step; scan_ws; scan_colon; scan_drop; scan_key_id; scan_keys;
               scan_lookup; SCAN_NAT_LIST_SINGLE; sk_all; sk_levelParams; sk_name; sk_type; sk_value;
               MEM; ARITH_EQ] @ SCAN_KEY_LITS) THEN
  length_cond_tac THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN REWRITE_TAC[scan_obj_step; scan_ws; FST; SND; LENGTH; ARITH_EQ; LT_SUC_REFL] THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC([scan_obj_step; scan_ws; scan_colon; scan_drop; scan_key_id; scan_keys;
               scan_lookup; SCAN_NAT_LIST_EMPTY; sk_all; sk_levelParams; sk_name; sk_type; sk_value;
               MEM; ARITH_EQ] @ SCAN_KEY_LITS) THEN
  length_cond_tac THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN REWRITE_TAC[scan_obj_step; scan_ws; FST; SND; LENGTH; ARITH_EQ; LT_SUC_REFL] THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC([scan_obj_step; scan_ws; scan_colon; scan_drop; scan_key_id; scan_keys;
               scan_lookup; SCAN_NAT_44; sk_all; sk_levelParams; sk_name; sk_type; sk_value;
               MEM; ARITH_EQ] @ SCAN_KEY_LITS) THEN
  length_cond_tac THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN REWRITE_TAC[scan_obj_step; scan_ws; FST; SND; LENGTH; ARITH_EQ; LT_SUC_REFL] THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC([scan_obj_step; scan_ws; scan_colon; scan_drop; scan_key_id; scan_keys;
               scan_lookup; SCAN_NAT_44; sk_all; sk_levelParams; sk_name; sk_type; sk_value;
               MEM; ARITH_EQ] @ SCAN_KEY_LITS) THEN
  length_cond_tac THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN REWRITE_TAC[scan_obj_step; scan_ws; FST; SND; LENGTH; ARITH_EQ; LT_SUC_REFL] THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC([scan_obj_step; scan_ws; scan_colon; scan_drop; scan_key_id; scan_keys;
               scan_lookup; SCAN_NAT_125; sk_all; sk_levelParams; sk_name; sk_type; sk_value;
               MEM; ARITH_EQ] @ SCAN_KEY_LITS) THEN
  length_cond_tac THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC[scan_obj_step; scan_ws; FST; SND; ALL; MEM; REVERSE; APPEND;
              sk_all; sk_levelParams; sk_name; sk_type; sk_value; ARITH_EQ; NOT_CONS_NIL]);;

let SCAN_RECORD_LINE_THM = prove
 (`!k j v. scan_record (line_thm k j v) =
       ScanOK (FullDeclaration sk_thm
         (ScanObject [(sk_all, ScanList [ScanNat k]); (sk_levelParams, ScanList []);
                      (sk_name, ScanNat k); (sk_type, ScanNat j); (sk_value, ScanNat v)])) []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[scan_record; scan_line; line_thm; tpl_thmAll; tpl_lpsName;
                                  tpl_type; tpl_value; tpl_close; APPEND; GSYM APPEND_ASSOC;
                                  scan_drop; scan_ws; ARITH_EQ] THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC([scan_line_step; scan_ws; scan_colon; scan_drop; scan_key_id; scan_keys;
               scan_lookup; scan_payloads; SCAN_THM_OBJ;
               sk_in; sk_il; sk_ie; sk_bvar; sk_sort; sk_succ; sk_param; sk_max; sk_imax;
               sk_str; sk_num; sk_app; sk_lam; sk_forallE; sk_letE; sk_const; sk_proj;
               sk_natVal; sk_strVal; sk_axiom; sk_def; sk_thm;
               MEM; ARITH_EQ] @ SCAN_KEY_LITS) THEN
  length_cond_tac THEN
  ONCE_REWRITE_TAC[SCAN_RUN_UNFOLD] THEN
  REWRITE_TAC[scan_line_step; scan_ws; scan_line_finish; scan_drop; FST; SND;
              sk_thm; sk_meta; sk_axiom; sk_def; sk_opaque; sk_quot; sk_inductive;
              MEM; ARITH_EQ; distinctness "option"]);;

let SPLITLINES_GO_NONEWLINE = prove
 (`!l cur. noNewline l ==> splitLines_go l cur = [APPEND cur l]`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[noNewline; splitLines_go; APPEND_NIL] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `APPEND (cur:num list) [h]`) THEN
  ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]);;

let SPLITLINES_SINGLE = prove
 (`!l. noNewline l ==> splitLines l = [l]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[splitLines] THEN
  ASM_SIMP_TAC[SPLITLINES_GO_NONEWLINE; APPEND]);;

let UPSTREAM_JSON_FALSE_IMP_FULL_CHUNKS = prove
 (`!chunks. upstreamJsonWithTheoremFalse chunks ==> full_chunksHaveFalseRecords chunks`,
  GEN_TAC THEN REWRITE_TAC[upstreamJsonWithTheoremFalse; full_chunksHaveFalseRecords; full_hasFalseRecords] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[SPLITLINES_APPEND_NL] THEN
  SIMP_TAC[SPLITLINES_SINGLE; NONEWLINE_TEMPLATES] THEN
  REWRITE_TAC[APPEND] THEN
  MAP_EVERY EXISTS_TAC
   [`splitLines before`;
    `splitLines b1`;
    `APPEND (splitLines b2) (APPEND (splitLines (line_nameStr k name)) (splitLines b3))`;
    `splitLines after`;
    `line_nameFalse i`;
    `line_constFalse j i`;
    `line_thm k j v`;
    `i:num`; `j:num`;
    `ScanObject [(sk_pre, ScanNat 0); (sk_str, ScanStr [70;97;108;115;101])]`;
    `ScanObject [(sk_name, ScanNat i); (sk_us, ScanList [])]`;
    `ScanObject [(sk_all, ScanList [ScanNat k]); (sk_levelParams, ScanList []);
                 (sk_name, ScanNat k); (sk_type, ScanNat j); (sk_value, ScanNat v)]`] THEN
  REWRITE_TAC[APPEND_ASSOC; SCAN_RECORD_LINE_NAMEFALSE; SCAN_RECORD_LINE_CONSTFALSE; SCAN_RECORD_LINE_THM;
              full_num; full_str; full_nums; full_array; full_get; full_fields;
              full_nat; full_string; full_list; scan_lookup; FST; SND; MAP;
              sk_pre; sk_str; sk_name; sk_us; sk_all; sk_levelParams; sk_type; sk_value; ARITH_EQ]);;

let source_json_false_bridge_theorems = [
  "SPLITLINES_APPEND_NL", SPLITLINES_APPEND_NL;
  "SCAN_NUM_NATTOASCII", SCAN_NUM_NATTOASCII;
  "SCAN_RECORD_LINE_NAMEFALSE", SCAN_RECORD_LINE_NAMEFALSE;
  "SCAN_RECORD_LINE_CONSTFALSE", SCAN_RECORD_LINE_CONSTFALSE;
  "SCAN_RECORD_LINE_THM", SCAN_RECORD_LINE_THM;
  "UPSTREAM_JSON_FALSE_IMP_FULL_CHUNKS", UPSTREAM_JSON_FALSE_IMP_FULL_CHUNKS];;

let () =
  assert (List.length (axioms()) = 3);
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("Nonclosed theorem " ^ name);
    Printf.printf "[SOURCE JSON FALSE BRIDGE VERIFIED] %s\n%!" name)
    source_json_false_bridge_theorems;;
