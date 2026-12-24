(* ========================================================================= *)
(* x64_words.ml: Genuine fixed-width 64-bit word and 8-bit byte types for    *)
(* the HOL Light port of ConAgua's scalar x64 semantics (`X64Words.v` /      *)
(* `Kraken/X64/Word.lean`).                                                  *)
(*                                                                           *)
(* Unlike an unbounded `num` model, `word64` and `byte8` are genuine         *)
(* finite types introduced via `new_type_definition` on                      *)
(*   `{n:num | n < 2^64}` and `{n:num | n < 2^8}`.                           *)
(* All operations and laws are derived purely inside the 3-axiom HOL Light   *)
(* kernel with zero extra axioms or unproved shortcuts.                      *)
(* ========================================================================= *)

let WORD64_MOD = new_definition `WORD64_MOD = 18446744073709551616`;;
let WORD64_HALF = new_definition `WORD64_HALF = 9223372036854775808`;;
let BYTE8_MOD = new_definition `BYTE8_MOD = 256`;;

let WORD64_MOD_POS = prove
 (`0 < WORD64_MOD`,
  REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let WORD64_MOD_NZ = prove
 (`~(WORD64_MOD = 0)`,
  REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let WORD64_HALF_POS = prove
 (`0 < WORD64_HALF /\ WORD64_HALF < WORD64_MOD /\ WORD64_HALF + WORD64_HALF = WORD64_MOD`,
  REWRITE_TAC[WORD64_HALF; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let BYTE8_MOD_POS = prove
 (`0 < BYTE8_MOD /\ ~(BYTE8_MOD = 0)`,
  REWRITE_TAC[BYTE8_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let WORD64_EXISTS = prove
 (`?n. n < WORD64_MOD`,
  EXISTS_TAC `0` THEN ACCEPT_TAC WORD64_MOD_POS);;

let BYTE8_EXISTS = prove
 (`?n. n < BYTE8_MOD`,
  EXISTS_TAC `0` THEN ACCEPT_TAC (CONJUNCT1 BYTE8_MOD_POS));;

(* Genuine fixed-width finite types via new_type_definition *)
let word64_tybij = new_type_definition "word64" ("mk_word64", "dest_word64") WORD64_EXISTS;;
let byte8_tybij = new_type_definition "byte8" ("mk_byte8", "dest_byte8") BYTE8_EXISTS;;

let W64 = new_definition `W64 n = mk_word64 (n MOD WORD64_MOD)`;;
let U64 = new_definition `U64 (w:word64) = dest_word64 w`;;

let B8 = new_definition `B8 n = mk_byte8 (n MOD BYTE8_MOD)`;;
let U8 = new_definition `U8 (b:byte8) = dest_byte8 b`;;

let U64_LT = prove
 (`!w. U64 w < WORD64_MOD`,
  GEN_TAC THEN REWRITE_TAC[U64] THEN
  MESON_TAC[word64_tybij]);;

let U64_W64 = prove
 (`!n. U64 (W64 n) = n MOD WORD64_MOD`,
  GEN_TAC THEN REWRITE_TAC[U64; W64] THEN
  MATCH_MP_TAC (MESON[word64_tybij] `(!r. r < WORD64_MOD ==> dest_word64 (mk_word64 r) = r)`) THEN
  MESON_TAC[DIVISION; WORD64_MOD_NZ]);;

let W64_U64 = prove
 (`!w. W64 (U64 w) = w`,
  GEN_TAC THEN REWRITE_TAC[W64; U64] THEN
  SUBGOAL_THEN `dest_word64 w MOD WORD64_MOD = dest_word64 w` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN MESON_TAC[word64_tybij];
    REWRITE_TAC[word64_tybij]]);;

let W64_EQ_IFF = prove
 (`!a b. a = b <=> U64 a = U64 b`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    DISCH_TAC THEN ONCE_REWRITE_TAC[GSYM W64_U64] THEN ASM_REWRITE_TAC[]]);;

let W64_MOD = prove
 (`!n. W64 (n MOD WORD64_MOD) = W64 n`,
  GEN_TAC THEN REWRITE_TAC[W64_EQ_IFF; U64_W64] THEN
  SIMP_TAC[MOD_MOD_REFL; WORD64_MOD_NZ]);;

let U8_LT = prove
 (`!b. U8 b < BYTE8_MOD`,
  GEN_TAC THEN REWRITE_TAC[U8] THEN MESON_TAC[byte8_tybij]);;

let U8_B8 = prove
 (`!n. U8 (B8 n) = n MOD BYTE8_MOD`,
  GEN_TAC THEN REWRITE_TAC[U8; B8] THEN
  MATCH_MP_TAC (MESON[byte8_tybij] `(!r. r < BYTE8_MOD ==> dest_byte8 (mk_byte8 r) = r)`) THEN
  MESON_TAC[DIVISION; BYTE8_MOD_POS]);;

let B8_U8 = prove
 (`!b. B8 (U8 b) = b`,
  GEN_TAC THEN REWRITE_TAC[B8; U8] THEN
  SUBGOAL_THEN `dest_byte8 b MOD BYTE8_MOD = dest_byte8 b` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN MESON_TAC[byte8_tybij];
    REWRITE_TAC[byte8_tybij]]);;

let B8_EQ_IFF = prove
 (`!a b. a = b <=> U8 a = U8 b`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    DISCH_TAC THEN ONCE_REWRITE_TAC[GSYM B8_U8] THEN ASM_REWRITE_TAC[]]);;

(* Pure recursive bitwise operations over finite width n *)
let bit_op_n = new_recursive_definition num_RECURSION
 `(!f a b. bit_op_n 0 f a b = 0) /\
  (!n f a b. bit_op_n (SUC n) f a b =
    (if f (ODD a) (ODD b) then 1 else 0) + 2 * bit_op_n n f (a DIV 2) (b DIV 2))`;;

let bit_test = new_definition
 `bit_test n k <=> ODD (n DIV (2 EXP k))`;;

let bit_parity_n = new_recursive_definition num_RECURSION
 `(!a. bit_parity_n 0 a <=> T) /\
  (!n a. bit_parity_n (SUC n) a <=> ~(ODD a <=> bit_parity_n n (a DIV 2)))`;;

(* 64-bit modular arithmetic and bitwise operations *)
let w64_add = new_definition `w64_add a b = W64 (U64 a + U64 b)`;;
let w64_sub = new_definition `w64_sub a b = W64 (U64 a + (WORD64_MOD - U64 b))`;;
let w64_mul = new_definition `w64_mul a b = W64 (U64 a * U64 b)`;;
let w64_mulhi = new_definition `w64_mulhi a b = W64 ((U64 a * U64 b) DIV WORD64_MOD)`;;
let w64_and = new_definition `w64_and a b = W64 (bit_op_n 64 (/\) (U64 a) (U64 b))`;;
let w64_or  = new_definition `w64_or  a b = W64 (bit_op_n 64 (\/) (U64 a) (U64 b))`;;
let w64_xor = new_definition `w64_xor a b = W64 (bit_op_n 64 (\x y. ~(x <=> y)) (U64 a) (U64 b))`;;
let w64_shl = new_definition `w64_shl a b = W64 (U64 a * (2 EXP (U64 b MOD 64)))`;;
let w64_shr = new_definition `w64_shr a b = W64 (U64 a DIV (2 EXP (U64 b MOD 64)))`;;
let w64_msb = new_definition `w64_msb a <=> WORD64_HALF <= U64 a`;;
let w64_sar = new_definition
 `w64_sar a b =
   let s = U64 b MOD 64 in
   if w64_msb a then
     W64 ((U64 a DIV (2 EXP s)) + (WORD64_MOD - (WORD64_MOD DIV (2 EXP s))))
   else W64 (U64 a DIV (2 EXP s))`;;

(* Signed and unsigned 64-bit comparisons *)
let w64_ult = new_definition `w64_ult a b <=> U64 a < U64 b`;;
let w64_ule = new_definition `w64_ule a b <=> U64 a <= U64 b`;;
let w64_slt = new_definition
 `w64_slt a b <=>
   (w64_msb a /\ ~w64_msb b) \/ ((w64_msb a <=> w64_msb b) /\ U64 a < U64 b)`;;
let w64_sle = new_definition `w64_sle a b <=> w64_slt a b \/ a = b`;;

(* Address offset by natural byte index *)
let w64_offset = new_definition `w64_offset a i = W64 (U64 a + i)`;;

(* Core modular laws *)
let W64_ADD_COMM = prove
 (`!a b. w64_add a b = w64_add b a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[w64_add] THEN
  AP_TERM_TAC THEN MATCH_ACCEPT_TAC ADD_SYM);;

let W64_ADD_0_R = prove
 (`!a. w64_add a (W64 0) = a`,
  GEN_TAC THEN REWRITE_TAC[w64_add; U64_W64; MOD_0; ADD_CLAUSES; W64_U64]);;

let W64_ADD_0_L = prove
 (`!a. w64_add (W64 0) a = a`,
  GEN_TAC THEN ONCE_REWRITE_TAC[W64_ADD_COMM] THEN REWRITE_TAC[W64_ADD_0_R]);;

let MOD_ADD_MOD_L = prove
 (`!a b n. (a MOD n + b) MOD n = (a + b) MOD n`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n = 0` THEN
  ASM_REWRITE_TAC[MOD_ZERO] THEN
  ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN
  ASM_SIMP_TAC[MOD_MOD_REFL]);;

let MOD_ADD_MOD_R = prove
 (`!a b n. (a + b MOD n) MOD n = (a + b) MOD n`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
  MATCH_ACCEPT_TAC MOD_ADD_MOD_L);;

let MOD_ADD_SELF_L = prove
 (`!m r. (m + r) MOD m = r MOD m`,
  REPEAT GEN_TAC THEN
  MP_TAC (SPECL [`1`; `m:num`; `r:num`] (CONJUNCT1 MOD_MULT_ADD)) THEN
  REWRITE_TAC[MULT_CLAUSES]);;

let W64_ADD_MOD_L = prove
 (`!m n. W64 ((m MOD WORD64_MOD) + n) = W64 (m + n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[W64_EQ_IFF; U64_W64; MOD_ADD_MOD_L]);;

let W64_ADD_MOD_R = prove
 (`!m n. W64 (m + (n MOD WORD64_MOD)) = W64 (m + n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[W64_EQ_IFF; U64_W64; MOD_ADD_MOD_R]);;

let W64_ADD_ASSOC = prove
 (`!a b c. w64_add (w64_add a b) c = w64_add a (w64_add b c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[w64_add; U64_W64; W64_ADD_MOD_L; W64_ADD_MOD_R; ADD_ASSOC]);;

let W64_SUB_REFL = prove
 (`!a. w64_sub a a = W64 0`,
  GEN_TAC THEN REWRITE_TAC[w64_sub; W64_EQ_IFF; U64_W64; MOD_0] THEN
  SUBGOAL_THEN `U64 a + (WORD64_MOD - U64 a) = WORD64_MOD` SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[ADD_SYM] THEN MATCH_MP_TAC SUB_ADD THEN
    MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[U64_LT];
    REWRITE_TAC[MOD_REFL]]);;

let W64_OFFSET_0 = prove
 (`!a. w64_offset a 0 = a`,
  GEN_TAC THEN REWRITE_TAC[w64_offset; ADD_CLAUSES; W64_U64]);;

let W64_OFFSET_SUC = prove
 (`!a i. w64_offset (w64_add a (W64 1)) i = w64_offset a (SUC i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[w64_offset; w64_add; U64_W64; W64_ADD_MOD_L; W64_ADD_MOD_R] THEN
  REWRITE_TAC[ADD_CLAUSES; GSYM ADD_ASSOC; ONE]);;

let W64_OFFSET_ADD = prove
 (`!a i j. w64_offset (w64_offset a i) j = w64_offset a (i + j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[w64_offset; U64_W64; W64_ADD_MOD_L; ADD_ASSOC]);;

let MOD_ADD_CANCEL_SMALL = prove
 (`!m x y a. ~(m = 0) /\ x < m /\ y < m /\ (a + x) MOD m = (a + y) MOD m ==> x = y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!u v. u < m /\ v < m /\ u <= v /\ (a + u) MOD m = (a + v) MOD m ==> u = v`
    (fun h -> DISJ_CASES_TAC (SPECL [`x:num`; `y:num`] LE_CASES) THENL
               [MATCH_MP_TAC h THEN ASM_REWRITE_TAC[];
                CONV_TAC SYM_CONV THEN MATCH_MP_TAC h THEN ASM_REWRITE_TAC[]]) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN
  DISCH_THEN (fun h ->
    let hu = CONJUNCT1 h in
    let h1 = CONJUNCT2 h in
    let hv_lt = CONJUNCT1 h1 in
    let h2 = CONJUNCT2 h1 in
    let hex = CONJUNCT1 h2 in
    let heq0 = CONJUNCT2 h2 in
    X_CHOOSE_THEN `d:num` (fun hv ->
      let heq = REWRITE_RULE[hv] heq0 in
      let hv_lt' = REWRITE_RULE[hv] hv_lt in
      ASSUME_TAC hu THEN ASSUME_TAC hv_lt' THEN SUBST_ALL_TAC hv THEN
      SUBGOAL_THEN `d < m` (fun hdlt ->
      SUBGOAL_THEN `d = 0` (fun th -> REWRITE_TAC[th; ADD_CLAUSES]) THEN
      ASM_CASES_TAC `(a + u) MOD m + d < m` THENL
       [SUBGOAL_THEN `((a + u) + d) MOD m = (a + u) MOD m + d` (fun h1 ->
          MP_TAC (REWRITE_RULE[GSYM ADD_ASSOC; GSYM heq] h1) THEN
          MP_TAC (SPECL [`(a + u) MOD m`; `0`; `d:num`] EQ_ADD_LCANCEL) THEN
          REWRITE_TAC[ADD_CLAUSES] THEN
          DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN
          DISCH_THEN (ACCEPT_TAC o SYM)) THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM MOD_ADD_MOD_L] THEN
        MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[];
        POP_ASSUM MP_TAC THEN REWRITE_TAC[NOT_LT; LE_EXISTS] THEN
        DISCH_THEN (X_CHOOSE_THEN `r:num` (fun hmr ->
          SUBGOAL_THEN `r < m` (fun hrm ->
          SUBGOAL_THEN `((a + u) + d) MOD m = r` (fun hmod1 ->
          SUBGOAL_THEN `(a + u) MOD m = r` (fun hmod2 ->
            MP_TAC (REWRITE_RULE[hmod2] hmr) THEN
            GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ADD_SYM] THEN
            REWRITE_TAC[EQ_ADD_RCANCEL] THEN
            DISCH_THEN (fun hdm ->
              MP_TAC (REWRITE_RULE[hdm] hdlt) THEN
              REWRITE_TAC[LT_REFL])) THEN
          MP_TAC (REWRITE_RULE[GSYM ADD_ASSOC] hmod1) THEN
          REWRITE_TAC[GSYM heq]) THEN
          GEN_REWRITE_TAC LAND_CONV [GSYM MOD_ADD_MOD_L] THEN
          REWRITE_TAC[hmr; MOD_ADD_SELF_L] THEN
          MATCH_MP_TAC MOD_LT THEN ACCEPT_TAC hrm) THEN
          SUBGOAL_THEN `m + r < m + m` (fun hlt ->
            ACCEPT_TAC (REWRITE_RULE[LT_ADD_LCANCEL] hlt)) THEN
          REWRITE_TAC[GSYM hmr] THEN
          MATCH_MP_TAC LT_ADD2 THEN REWRITE_TAC[hdlt] THEN
          MP_TAC (SPECL [`a + u:num`; `m:num`] DIVISION) THEN
          ASM_SIMP_TAC[]))]) THEN
      MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `u + d:num` THEN
      REWRITE_TAC[hv_lt'; LE_ADDR]) hex));;

let W64_OFFSET_INJ = prove
 (`!a i j. i < WORD64_MOD /\ j < WORD64_MOD /\ w64_offset a i = w64_offset a j ==> i = j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[w64_offset; W64_EQ_IFF; U64_W64] THEN STRIP_TAC THEN
  MATCH_MP_TAC MOD_ADD_CANCEL_SMALL THEN
  MAP_EVERY EXISTS_TAC [`WORD64_MOD`; `U64 a`] THEN
  ASM_REWRITE_TAC[WORD64_MOD_NZ]);;

let W64_SHL_0 = prove
 (`!a. w64_shl a (W64 0) = a`,
  GEN_TAC THEN REWRITE_TAC[w64_shl; U64_W64; MOD_0; EXP; MULT_CLAUSES; W64_U64]);;

let W64_SHR_0 = prove
 (`!a. w64_shr a (W64 0) = a`,
  GEN_TAC THEN REWRITE_TAC[w64_shr; U64_W64; MOD_0; EXP; DIV_1; W64_U64]);;

let W64_SUB_BORROW_IFF = prove
 (`!a b. ~(U64 (w64_sub a b) = U64 a - U64 b) <=> U64 a < U64 b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[w64_sub; U64_W64] THEN
  ASM_CASES_TAC `U64 a < U64 b` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `U64 a - U64 b = 0` SUBST1_TAC THENL
     [REWRITE_TAC[SUB_EQ_0] THEN MATCH_MP_TAC LT_IMP_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `U64 a + (WORD64_MOD - U64 b) < WORD64_MOD` ASSUME_TAC THENL
     [MP_TAC (REWRITE_RULE[LT_EXISTS] (SPEC `b:word64` U64_LT)) THEN
      DISCH_THEN (X_CHOOSE_THEN `r:num` ASSUME_TAC) THEN
      SUBGOAL_THEN `WORD64_MOD - U64 b = SUC r` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[ADD_SUB2]; ALL_TAC] THEN
      ASM_REWRITE_TAC[ADD_CLAUSES; LT_SUC; LT_ADD_RCANCEL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN
    SUBGOAL_THEN `~(WORD64_MOD - U64 b = 0)` MP_TAC THENL
     [REWRITE_TAC[SUB_EQ_0; NOT_LE; U64_LT];
      REWRITE_TAC[ADD_EQ_0; DE_MORGAN_THM] THEN CONV_TAC TAUT];
    ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[NOT_LT; LE_EXISTS] THEN
    DISCH_THEN (X_CHOOSE_THEN `d:num` ASSUME_TAC) THEN
    SUBGOAL_THEN `U64 a - U64 b = d` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[ADD_SUB2]; ALL_TAC] THEN
    SUBGOAL_THEN `U64 a + (WORD64_MOD - U64 b) = WORD64_MOD + d` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(U64 b + d) + (WORD64_MOD - U64 b) = (U64 b + (WORD64_MOD - U64 b)) + d` SUBST1_TAC THENL
       [REWRITE_TAC[ADD_AC]; ALL_TAC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
      MATCH_MP_TAC SUB_ADD THEN MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[U64_LT];
      ALL_TAC] THEN
    SUBGOAL_THEN `d < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `U64 a` THEN
      ASM_REWRITE_TAC[U64_LT; LE_ADDR]; ALL_TAC] THEN
    REWRITE_TAC[MOD_ADD_SELF_L] THEN ASM_SIMP_TAC[MOD_LT]]);;

let x64_words_theorems = [
  "U64_LT", U64_LT;
  "U64_W64", U64_W64;
  "W64_U64", W64_U64;
  "W64_EQ_IFF", W64_EQ_IFF;
  "W64_ADD_COMM", W64_ADD_COMM;
  "W64_ADD_ASSOC", W64_ADD_ASSOC;
  "W64_SUB_REFL", W64_SUB_REFL;
  "W64_OFFSET_0", W64_OFFSET_0;
  "W64_OFFSET_SUC", W64_OFFSET_SUC;
  "W64_OFFSET_INJ", W64_OFFSET_INJ;
  "W64_SUB_BORROW_IFF", W64_SUB_BORROW_IFF];;

let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("Nonclosed x64_words theorem: " ^ name);
    Printf.printf "[X64 WORDS VERIFIED] %s\n%!" name)
    x64_words_theorems;;
