(* ========================================================================= *)
(* agua_checker_abi_result.ml: Faithful HOL Light port of                    *)
(* `AguaLCheckerABIResult.v` and `X64OutputData.v` C-string byte memory:     *)
(*   1. `x64_regs_restored` (System V callee-saved `RBP, R14, R15, RBX,      *)
(*      R12, R13` + exact `RSP + 8` without wraparound), `agua_drv_accepts`, *)
(*      `agua_drv_err`, `agua_driver_outcome`, and                           *)
(*      `AGUA_DRIVER_OUTCOME_FROM_RETURN` /                                  *)
(*      `AGUA_DRIVER_OUTCOME_FROM_TRAMPOLINE`.                               *)
(*   2. Byte-memory slice predicate `x64_bytes_at`, null-terminated C-string *)
(*      predicate `x64_cstring` (`x64_valid_chars`, `x64_terminated`),       *)
(*      extensionality, ownership, preservation under disjoint stores, and   *)
(*      uniqueness (`X64_CSTRING_UNIQUE`) directly on fixed-width `word64`   *)
(*      byte-addressed memory.                                               *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats, zero MESON.                                          *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open Agua_l_syntax;;
open Agua_driver_outcome;;
open Agua_process_status;;
open X64_execution_bound;;
open X64_caller_verdict;;
open X64_trampoline_exit;;
open X64_memory_frames;;

(* ------------------------------------------------------------------------- *)
(* Part 1: `AguaLCheckerABIResult.v` — System V ABI Return & Driver Outcome  *)
(* ------------------------------------------------------------------------- *)
let x64_regs_restored = new_definition
 `x64_regs_restored (initial:x64_data) (final:x64_data) <=>
    U64 (x64_regs final RSP) = U64 (x64_regs initial RSP) + 8 /\
    x64_regs final RBP = x64_regs initial RBP /\
    x64_regs final R14 = x64_regs initial R14 /\
    x64_regs final R15 = x64_regs initial R15 /\
    x64_regs final RBX = x64_regs initial RBX /\
    x64_regs final R12 = x64_regs initial R12 /\
    x64_regs final R13 = x64_regs initial R13`;;

let agua_drv_accepts = new_definition
 `agua_drv_accepts (accept_pred:(num list)->(num list)->bool)
                   (input:num list) (pins:num list) <=>
    LENGTH input < HALF_MODULUS /\
    LENGTH pins < HALF_MODULUS /\
    accept_pred input pins`;;

let agua_drv_err = new_definition
 `agua_drv_err (first_fn:(num list)->(num list)->((word64 list)#l_mem) l_result)
               (second_fn:word64->l_mem->((word64 list)#l_mem) l_result)
               (input:num list) (pins:num list) (k:word64) <=>
    LENGTH input < HALF_MODULUS /\
    LENGTH pins < HALF_MODULUS /\
    ((?e. first_fn input pins = LError e /\ l_error_code e = k) \/
     (?vs m. first_fn input pins = LOk (vs, m) /\
       HALF_MODULUS <= U64 (l_hd0 vs) /\
       ?e. second_fn (w64_sub (l_hd0 vs) (W64 HALF_MODULUS)) m = LError e /\
           l_error_code e = k))`;;

let agua_driver_outcome = new_definition
 `agua_driver_outcome (accept_pred:(num list)->(num list)->bool)
                      (first_fn:(num list)->(num list)->((word64 list)#l_mem) l_result)
                      (second_fn:word64->l_mem->((word64 list)#l_mem) l_result)
                      (accept_word:word64)
                      (initial:x64_data) (target:word64)
                      (input:num list) (pins:num list) (s:x64_state) <=>
    x64_pc s = target /\
    x64_regs_restored initial (x64_machine s) /\
    (x64_regs (x64_machine s) RDX = W64 0 ==>
     x64_regs (x64_machine s) RAX = accept_word ==>
     agua_drv_accepts accept_pred input pins) /\
    (x64_regs (x64_machine s) RDX = W64 2 ==>
     agua_drv_err first_fn second_fn input pins (x64_regs (x64_machine s) RAX))`;;

let X64_REGS_RESTORED_FROM_SP = prove
 (`!sp initial final.
     x64_regs initial RSP = W64 sp /\
     sp + 8 < WORD64_MOD /\
     x64_regs final RSP = W64 (sp + 8) /\
     x64_regs final RBP = x64_regs initial RBP /\
     x64_regs final R14 = x64_regs initial R14 /\
     x64_regs final R15 = x64_regs initial R15 /\
     x64_regs final RBX = x64_regs initial RBX /\
     x64_regs final R12 = x64_regs initial R12 /\
     x64_regs final R13 = x64_regs initial R13 ==>
     x64_regs_restored initial final`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[x64_regs_restored; U64_W64] THEN
  SUBGOAL_THEN `sp < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 8` THEN
    ASM_REWRITE_TAC[LE_ADD]; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let X64_REGS_RESTORED_FROM_TRAMPOLINE_SP = prove
 (`!sp_base initial final.
     x64_regs initial RSP = W64 (sp_base + 48) /\
     sp_base + 56 < WORD64_MOD /\
     x64_regs final RSP = W64 (sp_base + 56) /\
     x64_regs final RBP = x64_regs initial RBP /\
     x64_regs final R14 = x64_regs initial R14 /\
     x64_regs final R15 = x64_regs initial R15 /\
     x64_regs final RBX = x64_regs initial RBX /\
     x64_regs final R12 = x64_regs initial R12 /\
     x64_regs final R13 = x64_regs initial R13 ==>
     x64_regs_restored initial final`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_REGS_RESTORED_FROM_SP THEN
  EXISTS_TAC `sp_base + 48` THEN
  SUBGOAL_THEN `(sp_base + 48) + 8 = sp_base + 56` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let AGUA_DRIVER_OUTCOME_FROM_RETURN = prove
 (`!accept_pred first_fn second_fn accept_word sp initial target input pins s.
     x64_regs initial RSP = W64 sp /\
     sp + 8 < WORD64_MOD /\
     x64_pc s = target /\
     x64_regs (x64_machine s) RSP = W64 (sp + 8) /\
     x64_regs (x64_machine s) RBP = x64_regs initial RBP /\
     x64_regs (x64_machine s) R14 = x64_regs initial R14 /\
     x64_regs (x64_machine s) R15 = x64_regs initial R15 /\
     x64_regs (x64_machine s) RBX = x64_regs initial RBX /\
     x64_regs (x64_machine s) R12 = x64_regs initial R12 /\
     x64_regs (x64_machine s) R13 = x64_regs initial R13 /\
     (~(x64_regs (x64_machine s) RDX = W64 1) ==>
        LENGTH input < HALF_MODULUS /\ LENGTH pins < HALF_MODULUS) /\
     (x64_regs (x64_machine s) RDX = W64 0 ==>
      x64_regs (x64_machine s) RAX = accept_word ==>
      accept_pred input pins) /\
     (x64_regs (x64_machine s) RDX = W64 2 ==>
      ((?e. first_fn input pins = LError e /\ l_error_code e = x64_regs (x64_machine s) RAX) \/
       (?vs m. first_fn input pins = LOk (vs, m) /\
         HALF_MODULUS <= U64 (l_hd0 vs) /\
         ?e. second_fn (w64_sub (l_hd0 vs) (W64 HALF_MODULUS)) m = LError e /\
             l_error_code e = x64_regs (x64_machine s) RAX))) ==>
     agua_driver_outcome accept_pred first_fn second_fn accept_word initial target input pins s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[agua_driver_outcome; agua_drv_accepts; agua_drv_err] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_REGS_RESTORED_FROM_SP THEN EXISTS_TAC `sp:num` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~(x64_regs (x64_machine s) RDX = W64 1) ==>
                   LENGTH (input:num list) < HALF_MODULUS /\ LENGTH (pins:num list) < HALF_MODULUS` THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[W64_EQ_IFF; U64_W64; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
      STRIP_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `x64_regs (x64_machine s) RDX = W64 0 ==>
                   x64_regs (x64_machine s) RAX = accept_word ==>
                   accept_pred (input:num list) (pins:num list)` THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]];
    DISCH_TAC THEN
    UNDISCH_TAC `~(x64_regs (x64_machine s) RDX = W64 1) ==>
                   LENGTH (input:num list) < HALF_MODULUS /\ LENGTH (pins:num list) < HALF_MODULUS` THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[W64_EQ_IFF; U64_W64; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
      STRIP_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `x64_regs (x64_machine s) RDX = W64 2 ==>
        (?e. (first_fn:(num list)->(num list)->((word64 list)#l_mem) l_result) input pins = LError e /\
             l_error_code e = x64_regs (x64_machine s) RAX) \/
        (?vs m. first_fn input pins = LOk (vs, m) /\
          HALF_MODULUS <= U64 (l_hd0 vs) /\
          ?e. (second_fn:word64->l_mem->((word64 list)#l_mem) l_result)
                (w64_sub (l_hd0 vs) (W64 HALF_MODULUS)) m = LError e /\
              l_error_code e = x64_regs (x64_machine s) RAX)` THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]]]);;

let AGUA_TRAMPOLINE_REGS_RESTORED_BOUNDED = prove
 (`!exe q0 q1 q2 q3 q4 q5 q6 q7 sp_base orig d target.
     x64_trampoline_finish_code exe q0 q1 q2 q3 q4 q5 q6 q7 /\
     x64_regs orig RSP = W64 (sp_base + 48) /\
     sp_base + 56 < WORD64_MOD /\
     x64_regs d RSP = W64 sp_base /\
     x64_trampoline_saves (x64_dmem d) sp_base orig target ==>
     x64_within exe
       (\s. x64_pc s = target /\
            x64_regs_restored orig (x64_machine s) /\
            x64_regs (x64_machine s) RAX = x64_regs d RAX /\
            x64_regs (x64_machine s) RDX = x64_regs d RDX /\
            x64_dmem (x64_machine s) = x64_dmem d)
       7 (MK_x64_state d q0)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC X64_WITHIN_WEAKEN THEN
  EXISTS_TAC
    `\s. x64_pc s = target /\
         x64_trampoline_returned sp_base orig d (x64_machine s)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_TRAMPOLINE_FINISH_BOUNDED_7 THEN
    MAP_EVERY EXISTS_TAC [`q1:word64`; `q2:word64`; `q3:word64`;
      `q4:word64`; `q5:word64`; `q6:word64`; `q7:word64`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `s:x64_state` THEN BETA_TAC THEN
    REWRITE_TAC[x64_trampoline_returned] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC X64_REGS_RESTORED_FROM_TRAMPOLINE_SP THEN
      EXISTS_TAC `sp_base:num` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: `X64OutputData.v` — Byte-Memory Slices and Null-Terminated CStrings*)
(* ------------------------------------------------------------------------- *)
let x64_bytes_at = new_recursive_definition list_RECURSION
 `(!m p. x64_bytes_at (m:word64->byte8 option) (p:word64) [] <=> T) /\
  (!m p (b:byte8) bs. x64_bytes_at m p (CONS b bs) <=>
     m p = SOME b /\ x64_bytes_at m (w64_add p (W64 1)) bs)`;;

let x64_valid_chars = new_recursive_definition list_RECURSION
 `(x64_valid_chars [] <=> T) /\
  (!n xs. x64_valid_chars (CONS n xs) <=> 1 <= n /\ n < 256 /\ x64_valid_chars xs)`;;

let x64_terminated = new_definition
 `x64_terminated (xs:num list) = APPEND (MAP B8 xs) [B8 0]`;;

let x64_cstring = new_definition
 `x64_cstring (m:word64->byte8 option) (p:word64) (xs:num list) <=>
    x64_valid_chars xs /\ x64_bytes_at m p (x64_terminated xs)`;;

let X64_BYTES_AT_INDEX = prove
 (`!bs m p.
     x64_bytes_at m p bs <=>
     (!i. i < LENGTH bs ==> m (w64_offset p i) = SOME (EL i bs))`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[x64_bytes_at; LENGTH] THENL
   [REWRITE_TAC[LT];
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [STRIP_TAC THEN INDUCT_TAC THENL
       [DISCH_TAC THEN REWRITE_TAC[W64_OFFSET_0; EL; HD] THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_TAC THEN REWRITE_TAC[GSYM W64_OFFSET_SUC; EL; TL] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        MP_TAC (ASSUME `SUC i < SUC (LENGTH (t:byte8 list))`) THEN REWRITE_TAC[LT_SUC]];
      DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM (MP_TAC o SPEC `0`) THEN
        REWRITE_TAC[LT_0; W64_OFFSET_0; EL; HD] THEN DISCH_THEN ACCEPT_TAC;
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        REWRITE_TAC[W64_OFFSET_SUC] THEN
        FIRST_X_ASSUM (MP_TAC o SPEC `SUC i`) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[LT_SUC];
          REWRITE_TAC[EL; TL] THEN DISCH_THEN ACCEPT_TAC]]]]);;

let X64_BYTES_AT_APPEND = prove
 (`!a b m p.
     x64_bytes_at m p (APPEND a b) <=>
     x64_bytes_at m p a /\ x64_bytes_at m (w64_offset p (LENGTH a)) b`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[APPEND; x64_bytes_at; LENGTH; W64_OFFSET_0] THEN
  ASM_REWRITE_TAC[W64_OFFSET_SUC; CONJ_ASSOC]);;

let X64_BYTES_AT_EXT = prove
 (`!bs m m' p.
     (!i. i < LENGTH bs ==> m (w64_offset p i) = m' (w64_offset p i)) /\
     x64_bytes_at m p bs ==>
     x64_bytes_at m' p bs`,
  REWRITE_TAC[X64_BYTES_AT_INDEX] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `(m:word64->byte8 option) (w64_offset p i)` THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_BYTES_AT_DISJOINT_STORE = prove
 (`!bs m a n v p.
     (!i j. i < LENGTH bs /\ j < n ==> ~(w64_offset p i = w64_offset a j)) /\
     x64_bytes_at m p bs ==>
     x64_bytes_at (x64_store n m a v) p bs`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_BYTES_AT_EXT THEN
  EXISTS_TAC `m:word64->byte8 option` THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC X64_STORE_OUTSIDE THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

let X64_BYTES_AT_OWNED = prove
 (`!bs m p i. x64_bytes_at m p bs /\ i < LENGTH bs ==> x64_owned m (w64_offset p i)`,
  REWRITE_TAC[X64_BYTES_AT_INDEX; x64_owned] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `EL i (bs:byte8 list)` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

let X64_CSTRING_EXT = prove
 (`!xs m m' p.
     (!i. i < SUC (LENGTH xs) ==> m (w64_offset p i) = m' (w64_offset p i)) /\
     x64_cstring m p xs ==>
     x64_cstring m' p xs`,
  REWRITE_TAC[x64_cstring; x64_terminated] THEN REPEAT STRIP_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_BYTES_AT_EXT THEN EXISTS_TAC `m:word64->byte8 option` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN
      REWRITE_TAC[LENGTH_APPEND; LENGTH_MAP; LENGTH; ADD_CLAUSES] THEN
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC]]);;

let X64_CSTRING_DISJOINT_STORE = prove
 (`!xs m a n v p.
     (!i j. i < SUC (LENGTH xs) /\ j < n ==> ~(w64_offset p i = w64_offset a j)) /\
     x64_cstring m p xs ==>
     x64_cstring (x64_store n m a v) p xs`,
  REWRITE_TAC[x64_cstring; x64_terminated] THEN REPEAT STRIP_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_BYTES_AT_DISJOINT_STORE THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[LENGTH_APPEND; LENGTH_MAP; LENGTH; ADD_CLAUSES] THEN
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC]]);;

let X64_B8_NEQ_ZERO = prove
 (`!n. 1 <= n /\ n < 256 ==> ~(B8 n = B8 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `U8 (B8 n) = U8 (B8 0)` MP_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[U8_B8; BYTE8_MOD; MOD_0] THEN
  SUBGOAL_THEN `n MOD 256 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `1 <= n` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_B8_INJ = prove
 (`!a b. a < 256 /\ b < 256 /\ B8 a = B8 b ==> a = b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `U8 (B8 a) = U8 (B8 b)` MP_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[U8_B8; BYTE8_MOD] THEN
  SUBGOAL_THEN `a MOD 256 = a` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `b MOD 256 = b` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN ACCEPT_TAC]);;

let X64_CSTRING_UNIQUE = prove
 (`!xs ys m p. x64_cstring m p xs /\ x64_cstring m p ys ==> xs = ys`,
  LIST_INDUCT_TAC THENL
   [LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
     [REWRITE_TAC[];
      REWRITE_TAC[x64_cstring; x64_terminated; x64_valid_chars; MAP; APPEND; x64_bytes_at] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `SOME (B8 0) = SOME (B8 h)` MP_TAC THENL
       [TRANS_TAC EQ_TRANS `(m:word64->byte8 option) p` THEN CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
      REWRITE_TAC[option_INJ] THEN DISCH_TAC THEN
      MP_TAC (SPEC `h:num` X64_B8_NEQ_ZERO) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[]];
    LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[x64_cstring; x64_terminated; x64_valid_chars; MAP; APPEND; x64_bytes_at] THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `SOME (B8 h) = SOME (B8 0)` MP_TAC THENL
       [TRANS_TAC EQ_TRANS `(m:word64->byte8 option) p` THEN CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
      REWRITE_TAC[option_INJ] THEN DISCH_TAC THEN
      MP_TAC (SPEC `h:num` X64_B8_NEQ_ZERO) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC THEN
      REWRITE_TAC[CONS_11] THEN CONJ_TAC THENL
       [MATCH_MP_TAC X64_B8_INJ THEN REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          SUBGOAL_THEN `SOME (B8 h) = SOME (B8 h')` MP_TAC THENL
           [TRANS_TAC EQ_TRANS `(m:word64->byte8 option) p` THEN CONJ_TAC THENL
             [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
              FIRST_ASSUM ACCEPT_TAC];
            REWRITE_TAC[option_INJ]]];
        FIRST_X_ASSUM (MP_TAC o SPECL [`t':num list`; `m:word64->byte8 option`; `w64_add p (W64 1)`]) THEN
        REWRITE_TAC[x64_cstring; x64_terminated] THEN
        DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let agua_checker_abi_result_theorems =
 [ "X64_REGS_RESTORED_FROM_SP", X64_REGS_RESTORED_FROM_SP;
   "X64_REGS_RESTORED_FROM_TRAMPOLINE_SP", X64_REGS_RESTORED_FROM_TRAMPOLINE_SP;
   "AGUA_DRIVER_OUTCOME_FROM_RETURN", AGUA_DRIVER_OUTCOME_FROM_RETURN;
   "AGUA_TRAMPOLINE_REGS_RESTORED_BOUNDED", AGUA_TRAMPOLINE_REGS_RESTORED_BOUNDED;
   "X64_BYTES_AT_INDEX", X64_BYTES_AT_INDEX;
   "X64_BYTES_AT_APPEND", X64_BYTES_AT_APPEND;
   "X64_BYTES_AT_EXT", X64_BYTES_AT_EXT;
   "X64_BYTES_AT_DISJOINT_STORE", X64_BYTES_AT_DISJOINT_STORE;
   "X64_BYTES_AT_OWNED", X64_BYTES_AT_OWNED;
   "X64_CSTRING_EXT", X64_CSTRING_EXT;
   "X64_CSTRING_DISJOINT_STORE", X64_CSTRING_DISJOINT_STORE;
   "X64_B8_NEQ_ZERO", X64_B8_NEQ_ZERO;
   "X64_B8_INJ", X64_B8_INJ;
   "X64_CSTRING_UNIQUE", X64_CSTRING_UNIQUE ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed Agua checker ABI result theorem: " ^ name);
      Printf.printf "[AGUA CHECKER ABI RESULT VERIFIED] %s\n%!" name)
    agua_checker_abi_result_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in agua_checker_abi_result";;
