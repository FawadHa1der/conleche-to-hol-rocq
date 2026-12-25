(* ========================================================================= *)
(* x64_numeric_output_format.ml: Faithful HOL Light port of                  *)
(* `X64OutputData.v` (format literals & signed 32-bit reason-table pointer   *)
(* arithmetic), `X64OutputFormat.v` (executable `puts`/`printf` byte         *)
(* formatter `x64_c_read`, `x64_decimal`, `x64_printf`, `x64_formatted`,     *)
(* and `X64_FORMATTED_EXACT_BYTES`), and end-to-end ELF64-to-stdout-UTF8     *)
(* execution capstones composing Modules 45-46 with `x64_formatted`.         *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats, zero MESON.                                          *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open X64_elf_mapping;;
open X64_elf_call;;
open X64_caller_verdict;;
open X64_main_tail;;
open X64_memory_frames;;
open Agua_checker_abi_result;;
open X64_output_sink;;
open X64_elf_sparse;;
open X64_code_overlay;;
open X64_loaded_execution;;
open X64_numeric_execution;;
open X64_sized_host;;
open X64_decode_checker;;
open X64_elf_checker_exec;;
open X64_elf_relocations;;
open X64_elf_main_call;;
open X64_numeric_print_guard;;
open X64_numeric_main_tail_elf;;
open X64_numeric_output_return;;
open X64_numeric_output_plt;;
open X64_numeric_output_tagged;;
open X64_numeric_main_prologue;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Executable `puts`/`printf` Byte Formatter (`X64OutputFormat.v`)   *)
(* ------------------------------------------------------------------------- *)
let x64_c_read = new_recursive_definition num_RECURSION
 `(!m p. x64_c_read 0 m p = NONE) /\
  (!k m p.
     x64_c_read (SUC k) m p =
       match m p with
       | NONE -> NONE
       | SOME b ->
           if U8 b = 0 then SOME []
           else match x64_c_read k m (w64_add p (W64 1)) with
                | NONE -> NONE
                | SOME rest -> SOME (CONS (U8 b) rest))`;;

let x64_decimal = new_recursive_definition num_RECURSION
 `(!x. x64_decimal 0 x = []) /\
  (!k x.
     x64_decimal (SUC k) x =
       if x < 10 then [48 + x]
       else APPEND (x64_decimal k (x DIV 10)) [48 + x MOD 10])`;;

let x64_joined = new_definition
 `x64_joined (part:(num list) option) (rest:(num list) option) : (num list) option =
    match part, rest with
    | SOME a, SOME b -> SOME (APPEND a b)
    | _ -> NONE`;;

let x64_printf_go = new_recursive_definition num_RECURSION
 `(!m fmt args.
     x64_printf_go 0 m fmt args =
       match fmt with
       | [] -> SOME []
       | CONS x tail -> NONE) /\
  (!k m fmt args.
     x64_printf_go (SUC k) m fmt args =
       match fmt with
       | [] -> SOME []
       | CONS x tail ->
           if x = 37 then
             match tail with
             | [] -> NONE
             | CONS a r1 ->
                 if a = 115 then
                   match args with
                   | [] -> NONE
                   | CONS p later ->
                       x64_joined (x64_c_read 256 m p) (x64_printf_go k m r1 later)
                 else if a = 108 then
                   match r1 with
                   | [] -> NONE
                   | CONS b r2 ->
                       if b = 108 then
                         match r2 with
                         | [] -> NONE
                         | CONS c more ->
                             if c = 117 then
                               match args with
                               | [] -> NONE
                               | CONS n later ->
                                   x64_joined (SOME (x64_decimal 20 (U64 n)))
                                     (x64_printf_go k m more later)
                             else NONE
                       else NONE
                 else NONE
           else
             match x64_printf_go k m tail args with
             | NONE -> NONE
             | SOME rest -> SOME (CONS x rest))`;;

let x64_printf = new_definition
 `x64_printf (m:word64->byte8 option) (fmt:num list) (args:word64 list) : (num list) option =
    x64_printf_go (LENGTH fmt) m fmt args`;;

let x64_formatted = new_definition
 `x64_formatted (value:num->word64) (s:x64_state) : (num list) option =
    let d = x64_machine s in
    let m = x64_dmem d in
    match x64_c_read 256 m (x64_regs d RDI) with
    | NONE -> NONE
    | SOME fmt ->
        if x64_pc s = value X64_GOT_PUTS then SOME (APPEND fmt [10])
        else if x64_pc s = value X64_GOT_PRINTF /\ x64_regs d RAX = W64 0 then
          x64_printf m fmt [x64_regs d RSI; x64_regs d RDX]
        else NONE`;;

let X64_CSTRING_NIL = prove
 (`!m p. x64_cstring m p [] ==> m p = SOME (B8 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_cstring; x64_valid_chars; x64_terminated; MAP; APPEND; x64_bytes_at] THEN
  DISCH_THEN ACCEPT_TAC);;

let X64_CSTRING_CONS = prove
 (`!m p x xs.
     x64_cstring m p (CONS x xs) ==>
     1 <= x /\ x < 256 /\ m p = SOME (B8 x) /\ x64_cstring m (w64_add p (W64 1)) xs`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_cstring; x64_valid_chars; x64_terminated; MAP; APPEND; x64_bytes_at] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_C_READ_EXACT = prove
 (`!xs p fuel m.
     x64_cstring m p xs /\ LENGTH xs < fuel ==> x64_c_read fuel m p = SOME xs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[LENGTH] THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `k:num` SUBST1_TAC) (SPEC `fuel:num` num_CASES) THENL
     [REWRITE_TAC[LT]; ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[x64_c_read] THEN
    SUBGOAL_THEN `m (p:word64) = SOME (B8 0)` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_CSTRING_NIL THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[U8_B8; BYTE8_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[LENGTH] THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `k:num` SUBST1_TAC) (SPEC `fuel:num` num_CASES) THENL
     [REWRITE_TAC[LT]; ALL_TAC] THEN
    REWRITE_TAC[LT_SUC] THEN DISCH_TAC THEN
    MP_TAC (MATCH_MP X64_CSTRING_CONS (ASSUME `x64_cstring m p (CONS h t)`)) THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    REWRITE_TAC[x64_c_read] THEN ASM_REWRITE_TAC[U8_B8; BYTE8_MOD] THEN
    SUBGOAL_THEN `h MOD 256 = h` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(h = 0) <=> F` SUBST1_TAC THENL
     [REWRITE_TAC[] THEN DISCH_THEN (fun eq ->
        MP_TAC (ASSUME `1 <= h`) THEN REWRITE_TAC[eq] THEN CONV_TAC NUM_REDUCE_CONV);
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `x64_c_read k m (w64_add p (W64 1)) = SOME t` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[]]]);;

let X64_PRINTF_LITERAL = prove
 (`!pre m fmt args body.
     ~(MEM 37 pre) /\ x64_printf m fmt args = SOME body ==>
     x64_printf m (APPEND pre fmt) args = SOME (APPEND pre body)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MEM; APPEND; DE_MORGAN_THM] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) ASSUME_TAC) THEN
  REWRITE_TAC[x64_printf; LENGTH; x64_printf_go] THEN
  SUBGOAL_THEN `(h = 37) <=> F` SUBST1_TAC THENL
   [REWRITE_TAC[] THEN DISCH_THEN (fun eq ->
      MP_TAC (ASSUME `~(37 = h)`) THEN REWRITE_TAC[eq]);
    ALL_TAC] THEN
  REWRITE_TAC[GSYM x64_printf] THEN
  SUBGOAL_THEN `x64_printf m (APPEND t fmt) args = SOME (APPEND t body)` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[]]);;

let X64_PRINTF_TWO_STRINGS = prove
 (`!m p q a b.
     x64_c_read 256 m p = SOME a /\ x64_c_read 256 m q = SOME b ==>
     x64_printf m X64_FMT_SS_NL [p; q] = SOME (APPEND a (APPEND b [10]))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[x64_printf; X64_FMT_SS_NL; LENGTH] THEN
  REWRITE_TAC[x64_printf_go] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[x64_joined]);;

let X64_DECIMAL_20_1 = prove
 (`x64_decimal 20 1 = [49]`,
  SUBGOAL_THEN `20 = SUC 19` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[x64_decimal] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_PRINTF_UNSIGNED_ONE = prove
 (`!m q. x64_printf m X64_FMT_OK_LLU [W64 1; q] = SOME X64_OUT_OK_1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_printf; X64_FMT_OK_LLU; X64_OUT_OK_1; LENGTH] THEN
  REWRITE_TAC[x64_printf_go] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_printf_go; x64_joined; U64_W64; WORD64_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_printf_go; x64_joined; X64_DECIMAL_20_1; APPEND]);;

(* Main theorem of `X64OutputFormat.v`: every bounded `x64_output_invocation`
   evaluates under the executable formatter `x64_formatted` to the exact byte list `xs`. *)
let X64_FORMATTED_EXACT_BYTES = prove
 (`!value s xs.
     ~(value X64_GOT_PUTS = value X64_GOT_PRINTF) /\
     x64_output_invocation value s xs /\
     LENGTH xs <= 212 ==>
     x64_formatted value s = SOME xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_output_invocation] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[x64_formatted; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
   [(* Case 1: puts *)
    MP_TAC (REWRITE_RULE[x64_output_inv_puts; x64_output_arg]
      (ASSUME `x64_output_inv_puts value s xs`)) THEN
    DISCH_THEN (X_CHOOSE_THEN `text:num list` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    SUBGOAL_THEN `LENGTH (text:num list) < 256` ASSUME_TAC THENL
     [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `212` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH (xs:num list)` THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; LE_ADD]; FIRST_ASSUM ACCEPT_TAC];
        CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_c_read 256 (x64_dmem (x64_machine s)) (x64_regs (x64_machine s) RDI) = SOME text`
      SUBST1_TAC THENL
     [MATCH_MP_TAC X64_C_READ_EXACT THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    (* Case 2: printf("ok %llu\n", 1) *)
    MP_TAC (REWRITE_RULE[x64_output_inv_u1; x64_output_arg]
      (ASSUME `x64_output_inv_u1 value s xs`)) THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `x64_c_read 256 (x64_dmem (x64_machine s)) (x64_regs (x64_machine s) RDI) = SOME X64_FMT_OK_LLU`
      SUBST1_TAC THENL
     [MATCH_MP_TAC X64_C_READ_EXACT THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[X64_FMT_OK_LLU; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `((value:num->word64) X64_GOT_PRINTF = value X64_GOT_PUTS) <=> F` SUBST1_TAC THENL
     [REWRITE_TAC[] THEN DISCH_THEN (fun eq ->
        MP_TAC (ASSUME `~((value:num->word64) X64_GOT_PUTS = value X64_GOT_PRINTF)`) THEN
        REWRITE_TAC[eq]);
      REWRITE_TAC[X64_PRINTF_UNSIGNED_ONE]];
    (* Case 3: printf(pre ++ "%s%s\n", sep, msg) *)
    MP_TAC (REWRITE_RULE[x64_output_inv_two; x64_output_arg]
      (ASSUME `x64_output_inv_two value s xs`)) THEN
    DISCH_THEN (X_CHOOSE_THEN `pre:num list` (X_CHOOSE_THEN `sep:num list`
      (X_CHOOSE_THEN `msg:num list` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
    SUBGOAL_THEN `LENGTH (pre:num list) + LENGTH (sep:num list) + LENGTH (msg:num list) <= 212`
      ASSUME_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH (xs:num list)` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; ADD_ASSOC; LE_ADD]; FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH (APPEND (pre:num list) X64_FMT_SS_NL) < 256 /\
                  LENGTH (sep:num list) < 256 /\ LENGTH (msg:num list) < 256`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[LENGTH_APPEND; X64_FMT_SS_NL; LENGTH] THEN
        CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
        MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `212 + 5` THEN CONJ_TAC THENL
         [REWRITE_TAC[LE_ADD_RCANCEL] THEN
          MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH (pre:num list) + LENGTH (sep:num list) + LENGTH (msg:num list)` THEN
          ASM_REWRITE_TAC[LE_ADD];
          CONV_TAC NUM_REDUCE_CONV];
        MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `212` THEN CONJ_TAC THENL
         [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH (pre:num list) + LENGTH (sep:num list) + LENGTH (msg:num list)` THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH (sep:num list) + LENGTH (msg:num list)` THEN
            REWRITE_TAC[LE_ADD; LE_ADDR];
            FIRST_ASSUM ACCEPT_TAC];
          CONV_TAC NUM_REDUCE_CONV];
        MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `212` THEN CONJ_TAC THENL
         [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH (pre:num list) + LENGTH (sep:num list) + LENGTH (msg:num list)` THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH (sep:num list) + LENGTH (msg:num list)` THEN
            REWRITE_TAC[LE_ADDR];
            FIRST_ASSUM ACCEPT_TAC];
          CONV_TAC NUM_REDUCE_CONV]];
      ALL_TAC] THEN
    SUBGOAL_THEN
      `x64_c_read 256 (x64_dmem (x64_machine s)) (x64_regs (x64_machine s) RDI) =
       SOME (APPEND pre X64_FMT_SS_NL)` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_C_READ_EXACT THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `((value:num->word64) X64_GOT_PRINTF = value X64_GOT_PUTS) <=> F` SUBST1_TAC THENL
     [REWRITE_TAC[] THEN DISCH_THEN (fun eq ->
        MP_TAC (ASSUME `~((value:num->word64) X64_GOT_PUTS = value X64_GOT_PRINTF)`) THEN
        REWRITE_TAC[eq]);
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC X64_PRINTF_LITERAL THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC X64_PRINTF_TWO_STRINGS THEN CONJ_TAC THEN
      MATCH_MP_TAC X64_C_READ_EXACT THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: Exact Format Literals & Signed Reason-Table Pointer Arithmetic    *)
(* ------------------------------------------------------------------------- *)
let x64_accept_text  = new_definition `x64_accept_text  = [97; 99; 99; 101; 112; 116]`;;
let x64_exhaust_text = new_definition `x64_exhaust_text = [101; 120; 104; 97; 117; 115; 116; 101; 100]`;;
let x64_reject_pre   = new_definition `x64_reject_pre   = [114; 101; 106; 101; 99; 116; 101; 100]`;;
let x64_decline_pre  = new_definition `x64_decline_pre  = [100; 101; 99; 108; 105; 110; 101; 100]`;;
let x64_error_pre    = new_definition `x64_error_pre    = [101; 114; 114; 111; 114]`;;
let x64_empty_text   = new_definition `x64_empty_text : num list = []`;;
let x64_colon_text   = new_definition `x64_colon_text   = [58; 32]`;;

let x64_out_prefix_of = new_definition
 `x64_out_prefix_of (cls:num) : num list =
    if cls = 2 then x64_decline_pre
    else if cls = 1 then x64_reject_pre
    else x64_error_pre`;;

let valid_chars_tac =
  REWRITE_TAC[x64_valid_chars; ALL; APPEND] THEN CONV_TAC NUM_REDUCE_CONV;;

let X64_ACCEPT_VALID = prove
 (`x64_valid_chars x64_accept_text`,
  REWRITE_TAC[x64_accept_text] THEN valid_chars_tac);;

let X64_EXHAUST_VALID = prove
 (`x64_valid_chars x64_exhaust_text`,
  REWRITE_TAC[x64_exhaust_text] THEN valid_chars_tac);;

let X64_OK_VALID = prove
 (`x64_valid_chars X64_FMT_OK_LLU`,
  REWRITE_TAC[X64_FMT_OK_LLU] THEN valid_chars_tac);;

let X64_EMPTY_VALID = prove
 (`x64_valid_chars x64_empty_text`,
  REWRITE_TAC[x64_empty_text] THEN valid_chars_tac);;

let X64_COLON_VALID = prove
 (`x64_valid_chars x64_colon_text`,
  REWRITE_TAC[x64_colon_text] THEN valid_chars_tac);;

let X64_REJECT_NO_PCT = prove
 (`~(MEM 37 x64_reject_pre)`,
  REWRITE_TAC[x64_reject_pre; MEM] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_DECLINE_NO_PCT = prove
 (`~(MEM 37 x64_decline_pre)`,
  REWRITE_TAC[x64_decline_pre; MEM] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_ERROR_NO_PCT = prove
 (`~(MEM 37 x64_error_pre)`,
  REWRITE_TAC[x64_error_pre; MEM] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_OUT_PREFIX_NO_PCT = prove
 (`!cls. ~(MEM 37 (x64_out_prefix_of cls))`,
  GEN_TAC THEN REWRITE_TAC[x64_out_prefix_of] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[X64_DECLINE_NO_PCT];
    COND_CASES_TAC THEN REWRITE_TAC[X64_REJECT_NO_PCT; X64_ERROR_NO_PCT]]);;

let X64_OUT_PREFIX_LEN_LE_8 = prove
 (`!cls. LENGTH (x64_out_prefix_of cls) <= 8`,
  GEN_TAC THEN REWRITE_TAC[x64_out_prefix_of] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[x64_decline_pre; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    COND_CASES_TAC THEN REWRITE_TAC[x64_reject_pre; x64_error_pre; LENGTH] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

(* Exact signed 32-bit negative-offset reason-table pointer arithmetic (`X64OutputData.signed_value`):
   For any reason string at ELF offset `pos <= 12400`, adding the sign-extended 32-bit displacement
   `4294967296 - (1454308 - pos)` to the table base `W64 (1454308 + bias)` yields `W64 (pos + bias)`. *)
let X64_SIGNED_REASON_PTR = prove
 (`!bias pos.
     pos <= 12400 ==>
     w64_add (x64_sign32_w64 (4294967296 - (1454308 - pos))) (W64 (1454308 + bias)) =
     W64 (pos + bias)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1454308 - pos <= 1454308 /\ 1454308 - pos < 2147483648`
    (CONJUNCTS_THEN ASSUME_TAC) THENL
   [SUBGOAL_THEN `1454308 - pos <= 1454308` ASSUME_TAC THENL
     [SUBGOAL_THEN `pos <= 1454308` ASSUME_TAC THENL
       [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `12400` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
        GEN_REWRITE_TAC RAND_CONV [GSYM (MATCH_MP SUB_ADD (ASSUME `pos <= 1454308`))] THEN
        REWRITE_TAC[LE_ADD]];
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `1454308` THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC NUM_REDUCE_CONV]];
    ALL_TAC] THEN
  SUBGOAL_THEN `1454308 - pos <= 4294967296 /\ 1 <= 1454308 - pos`
    (CONJUNCTS_THEN ASSUME_TAC) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `1454308` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      GEN_REWRITE_TAC I [GSYM (SPECL [`1`; `1454308 - pos`; `pos:num`] LE_ADD_RCANCEL)] THEN
      SUBGOAL_THEN `(1454308 - pos) + pos = 1454308` SUBST1_TAC THENL
       [MATCH_MP_TAC SUB_ADD THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `12400` THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `1 + 12400` THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[LE_ADD_LCANCEL]; CONV_TAC NUM_REDUCE_CONV]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `4294967296 - (1454308 - pos) < 4294967296` ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [GSYM (SPECL [`4294967296 - (1454308 - pos)`; `4294967296`; `1454308 - pos`] LT_ADD_RCANCEL)] THEN
    SUBGOAL_THEN `(4294967296 - (1454308 - pos)) + (1454308 - pos) = 4294967296` SUBST1_TAC THENL
     [MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC;
      GEN_REWRITE_TAC LAND_CONV [GSYM (SPEC `4294967296` (CONJUNCT1 (CONJUNCT2 ADD_CLAUSES)))] THEN
      REWRITE_TAC[LT_ADD_LCANCEL] THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `1` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(4294967296 - (1454308 - pos) < 2147483648)` ASSUME_TAC THENL
   [REWRITE_TAC[NOT_LT] THEN
    GEN_REWRITE_TAC I [GSYM (SPECL [`2147483648`; `4294967296 - (1454308 - pos)`; `1454308 - pos`] LE_ADD_RCANCEL)] THEN
    SUBGOAL_THEN `(4294967296 - (1454308 - pos)) + (1454308 - pos) = 4294967296` SUBST1_TAC THENL
     [MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2147483648 + 1454308` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[LE_ADD_LCANCEL]; CONV_TAC NUM_REDUCE_CONV]];
    ALL_TAC] THEN
  REWRITE_TAC[x64_sign32_w64; x64_lo32; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN ASM_SIMP_TAC[MOD_LT] THEN
  SUBGOAL_THEN `(WORD64_MOD - 4294967296) + (4294967296 - (1454308 - pos)) =
                WORD64_MOD - (1454308 - pos)` SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [GSYM (SPECL [`(WORD64_MOD - 4294967296) + (4294967296 - (1454308 - pos))`;
                                    `WORD64_MOD - (1454308 - pos)`; `1454308 - pos`] EQ_ADD_RCANCEL)] THEN
    REWRITE_TAC[GSYM ADD_ASSOC] THEN
    SUBGOAL_THEN `(4294967296 - (1454308 - pos)) + (1454308 - pos) = 4294967296` SUBST1_TAC THENL
     [MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(WORD64_MOD - 4294967296) + 4294967296 = WORD64_MOD` SUBST1_TAC THENL
     [MATCH_MP_TAC SUB_ADD THEN REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN MATCH_MP_TAC SUB_ADD THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `4294967296` THEN
    ASM_REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[W64_ADD_W64; W64_EQ_IFF; U64_W64] THEN
  SUBGOAL_THEN `(WORD64_MOD - (1454308 - pos)) + (1454308 + bias) = WORD64_MOD + (pos + bias)`
    SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [GSYM (SPECL [`(WORD64_MOD - (1454308 - pos)) + (1454308 + bias)`;
                                    `WORD64_MOD + (pos + bias)`; `1454308 - pos`] EQ_ADD_RCANCEL)] THEN
    SUBGOAL_THEN `((WORD64_MOD - (1454308 - pos)) + (1454308 + bias)) + (1454308 - pos) =
                  ((WORD64_MOD - (1454308 - pos)) + (1454308 - pos)) + (1454308 + bias)` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w)); ALL_TAC] THEN
    SUBGOAL_THEN `(WORD64_MOD - (1454308 - pos)) + (1454308 - pos) = WORD64_MOD` SUBST1_TAC THENL
     [MATCH_MP_TAC SUB_ADD THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `4294967296` THEN
      ASM_REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `(WORD64_MOD + (pos + bias)) + (1454308 - pos) =
                  WORD64_MOD + (((1454308 - pos) + pos) + bias)` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w)); ALL_TAC] THEN
    SUBGOAL_THEN `(1454308 - pos) + pos = 1454308` SUBST1_TAC THENL
     [MATCH_MP_TAC SUB_ADD THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `12400` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      REFL_TAC];
    REWRITE_TAC[MOD_ADD_SELF_L]]);;

(* Storing 8 bytes at stack address `sp >= 2642696 + bias` preserves any C-string below `2642696 + bias` *)
let X64_STORE_DISJOINT_CSTRING_BELOW = prove
 (`!m a xs bias sp v.
     x64_cstring m (W64 (a + bias)) xs /\
     a + (LENGTH xs + 1) <= 2642696 /\
     2642696 + bias <= sp /\
     sp + 8 < WORD64_MOD ==>
     x64_cstring (x64_store 8 m (W64 sp) v) (W64 (a + bias)) xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_cstring] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
                (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[x64_terminated; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 3: End-to-End ELF64 -> PLT -> Libc -> Exact Stdout Bytes Capstones   *)
(* ------------------------------------------------------------------------- *)
let X64_PLT_ACCEPT_FORMATTED = prove
 (`!bias value d sp slotOld.
     ~(value X64_GOT_PUTS = value X64_GOT_PRINTF) /\
     x64_output_loaded (x64_dmem d) bias /\
     x64_plt_loaded bias value (x64_dmem d) /\
     x64_cstring (x64_dmem d) (W64 (10639 + bias)) x64_accept_text /\
     x64_regs d RSP = W64 (sp + 8) /\
     2642696 + bias <= sp /\
     sp + 8 < WORD64_MOD /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld ==>
     x64_terminates x64_plt_step
       (\s. x64_pc s = value X64_GOT_PUTS /\
            x64_formatted value s = SOME [97; 99; 99; 101; 112; 116; 10])
       (MK_x64_state d (W64 (1499863 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_PLT_ACCEPT_TO_LIBC THEN
  MAP_EVERY EXISTS_TAC [`value:num->word64`; `sp:num`; `slotOld:num`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  BETA_TAC THEN REWRITE_TAC[x64_pc; X64_GOT_PUTS] THEN
  MATCH_MP_TAC X64_FORMATTED_EXACT_BYTES THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_output_invocation] THEN DISJ1_TAC THEN
    REWRITE_TAC[x64_output_inv_puts; x64_output_arg; x64_pc; x64_machine; X64_GOT_PUTS] THEN
    EXISTS_TAC `x64_accept_text` THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x64_call_state; x64_call_sp; X64_DMEM_SET_REG; X64_DMEM_SET_MEM;
                  X64_REGS_SET_REG; X64_REGS_SET_MEM; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[X64_W64_SUB_8] THEN
      MATCH_MP_TAC X64_STORE_DISJOINT_CSTRING_BELOW THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[x64_accept_text; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[x64_accept_text; APPEND]];
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_PLT_RESOURCE_FORMATTED = prove
 (`!bias value d sp slotOld.
     ~(value X64_GOT_PUTS = value X64_GOT_PRINTF) /\
     x64_output_loaded (x64_dmem d) bias /\
     x64_plt_loaded bias value (x64_dmem d) /\
     x64_cstring (x64_dmem d) (W64 (11070 + bias)) x64_exhaust_text /\
     x64_regs d RSI = W64 1 /\
     x64_regs d RSP = W64 (sp + 8) /\
     2642696 + bias <= sp /\
     sp + 8 < WORD64_MOD /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld ==>
     x64_terminates x64_plt_step
       (\s. x64_pc s = value X64_GOT_PUTS /\
            x64_formatted value s = SOME [101; 120; 104; 97; 117; 115; 116; 101; 100; 10])
       (MK_x64_state d (W64 (1499827 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_PLT_RESOURCE_TO_LIBC THEN
  MAP_EVERY EXISTS_TAC [`value:num->word64`; `sp:num`; `slotOld:num`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  BETA_TAC THEN REWRITE_TAC[x64_pc; X64_GOT_PUTS] THEN
  MATCH_MP_TAC X64_FORMATTED_EXACT_BYTES THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_output_invocation] THEN DISJ1_TAC THEN
    REWRITE_TAC[x64_output_inv_puts; x64_output_arg; x64_pc; x64_machine; X64_GOT_PUTS] THEN
    EXISTS_TAC `x64_exhaust_text` THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x64_call_state; x64_call_sp; x64_compared_rsi1;
                  X64_DMEM_SET_REG; X64_DMEM_SET_MEM; X64_DMEM_SET_FLAGS;
                  X64_REGS_SET_REG; X64_REGS_SET_MEM; X64_REGS_SET_FLAGS;
                  distinctness "reg16"] THEN
      ASM_REWRITE_TAC[X64_W64_SUB_8] THEN
      MATCH_MP_TAC X64_STORE_DISJOINT_CSTRING_BELOW THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[x64_exhaust_text; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[x64_exhaust_text; APPEND]];
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_PLT_OK_FORMATTED = prove
 (`!bias value d sp slotOld.
     ~(value X64_GOT_PUTS = value X64_GOT_PRINTF) /\
     x64_output_loaded (x64_dmem d) bias /\
     x64_plt_loaded bias value (x64_dmem d) /\
     x64_cstring (x64_dmem d) (W64 (4713 + bias)) X64_FMT_OK_LLU /\
     x64_regs d RSI = W64 0 /\
     x64_regs d RDI = W64 1 /\
     x64_regs d RSP = W64 (sp + 8) /\
     2642696 + bias <= sp /\
     sp + 8 < WORD64_MOD /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld ==>
     x64_terminates x64_plt_step
       (\s. x64_pc s = value X64_GOT_PRINTF /\
            x64_formatted value s = SOME [111; 107; 32; 49; 10])
       (MK_x64_state d (W64 (1499827 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_PLT_OK_TO_LIBC THEN
  MAP_EVERY EXISTS_TAC [`value:num->word64`; `sp:num`; `slotOld:num`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `out:x64_data` THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BETA_TAC THEN REWRITE_TAC[x64_pc; X64_GOT_PRINTF] THEN
  MATCH_MP_TAC X64_FORMATTED_EXACT_BYTES THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_output_invocation] THEN DISJ2_TAC THEN DISJ1_TAC THEN
    REWRITE_TAC[x64_output_inv_u1; x64_output_arg; x64_pc; x64_machine;
                X64_GOT_PRINTF; X64_OUT_OK_1] THEN
    ASM_REWRITE_TAC[x64_call_sp; X64_W64_SUB_8] THEN
    MATCH_MP_TAC X64_STORE_DISJOINT_CSTRING_BELOW THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[X64_FMT_OK_LLU; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* Tagged failure path (`decline`/`reject`/`error`) -> `printf` -> exact formatted stdout bytes *)
let X64_PLT_TAGGED_FORMATTED = prove
 (`!bias value d sp slotOld msg_va msg.
     ~(value X64_GOT_PUTS = value X64_GOT_PRINTF) /\
     x64_output_loaded (x64_dmem d) bias /\
     x64_plt_loaded bias value (x64_dmem d) /\
     ~(x64_regs d RSI = W64 1) /\
     ~(x64_regs d RSI = W64 0) /\
     x64_regs d RSP = W64 (sp + 8) /\
     2642696 + bias <= sp /\
     sp + 8 < WORD64_MOD /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     x64_cstring (x64_dmem d) (W64 (x64_out_format_of (x64_out_tag (x64_regs d RDI)) + bias))
       (APPEND (x64_out_prefix_of (x64_out_tag (x64_regs d RDI))) X64_FMT_SS_NL) /\
     x64_cstring (x64_dmem d) (W64 (4286 + bias)) x64_empty_text /\
     x64_cstring (x64_dmem d) (W64 (11080 + bias)) x64_colon_text /\
     x64_cstring (x64_dmem d) (W64 (msg_va + bias)) msg /\
     msg_va + (LENGTH msg + 1) <= 2642696 /\
     LENGTH msg <= 200 /\
     (U64 (x64_regs d RDI) <= 639 ==>
      ?raw. x64_load 4 (x64_dmem d) (x64_out_table_entry bias (x64_out_why (x64_regs d RDI))) = SOME raw /\
            w64_add (x64_sign32_w64 raw) (W64 (1454308 + bias)) = W64 (msg_va + bias)) /\
     (639 < U64 (x64_regs d RDI) ==> msg_va = 8473) ==>
     x64_terminates x64_plt_step
       (\s. x64_pc s = value X64_GOT_PRINTF /\
            x64_formatted value s =
              SOME (APPEND (x64_out_prefix_of (x64_out_tag (x64_regs d RDI)))
                     (APPEND (if x64_out_why (x64_regs d RDI) = 0 then x64_empty_text else x64_colon_text)
                       (APPEND msg [10]))))
       (MK_x64_state d (W64 (1499827 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_PLT_TAGGED_TO_LIBC THEN
  MAP_EVERY EXISTS_TAC [`value:num->word64`; `sp:num`; `slotOld:num`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
      `?raw. x64_load 4 (x64_dmem d) (x64_out_table_entry bias (x64_out_why (x64_regs d RDI))) = SOME raw /\
             w64_add (x64_sign32_w64 raw) (W64 (1454308 + bias)) = W64 (msg_va + bias)`
      (X_CHOOSE_THEN `raw:num` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `raw:num` THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `out:x64_data` THEN REWRITE_TAC[x64_tagged_call_post; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BETA_TAC THEN REWRITE_TAC[x64_pc; X64_GOT_PRINTF] THEN
  SUBGOAL_THEN `x64_regs out RDX = W64 (msg_va + bias)` ASSUME_TAC THENL
   [UNDISCH_TAC `x64_out_message (x64_dmem d) bias (x64_regs d RDI) (x64_regs out RDX)` THEN
    REWRITE_TAC[x64_out_message] THEN
    DISCH_THEN (DISJ_CASES_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
                  (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `r1:num` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THENL
     [SUBGOAL_THEN `msg_va = 8473` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
      SUBGOAL_THEN
        `?r2. x64_load 4 (x64_dmem d) (x64_out_table_entry bias (x64_out_why (x64_regs d RDI))) = SOME r2 /\
              w64_add (x64_sign32_w64 r2) (W64 (1454308 + bias)) = W64 (msg_va + bias)`
        (X_CHOOSE_THEN `r2:num` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `r1:num = r2` SUBST_ALL_TAC THENL
       [MP_TAC (TRANS (SYM (ASSUME `x64_load 4 (x64_dmem d) (x64_out_table_entry bias (x64_out_why (x64_regs d RDI))) = SOME r1`))
                  (ASSUME `x64_load 4 (x64_dmem d) (x64_out_table_entry bias (x64_out_why (x64_regs d RDI))) = SOME r2`)) THEN
        REWRITE_TAC[injectivity "option"];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_FORMATTED_EXACT_BYTES THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_output_invocation] THEN DISJ2_TAC THEN DISJ2_TAC THEN
    REWRITE_TAC[x64_output_inv_two; x64_output_arg; x64_pc; x64_machine; X64_GOT_PRINTF] THEN
    MAP_EVERY EXISTS_TAC
     [`x64_out_prefix_of (x64_out_tag (x64_regs d RDI))`;
      `if x64_out_why (x64_regs d RDI) = 0 then x64_empty_text else x64_colon_text`;
      `msg:num list`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[X64_OUT_PREFIX_NO_PCT];
      ASM_REWRITE_TAC[x64_call_sp; X64_W64_SUB_8] THEN
      MATCH_MP_TAC X64_STORE_DISJOINT_CSTRING_BELOW THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[LENGTH_APPEND; X64_FMT_SS_NL; LENGTH] THEN
      CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
      SUBGOAL_THEN `x64_out_format_of (x64_out_tag (x64_regs d RDI)) <= 10259` ASSUME_TAC THENL
       [REWRITE_TAC[x64_out_format_of] THEN COND_CASES_TAC THENL
         [REWRITE_TAC[LE_REFL]; COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV];
        ALL_TAC] THEN
      MP_TAC (SPEC `x64_out_tag (x64_regs d RDI)` X64_OUT_PREFIX_LEN_LE_8) THEN DISCH_TAC THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `10259 + (8 + 5 + 1)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LE_ADD2 THEN ASM_REWRITE_TAC[ADD_ASSOC; LE_ADD_RCANCEL];
        CONV_TAC NUM_REDUCE_CONV];
      ASM_REWRITE_TAC[x64_call_sp; X64_W64_SUB_8] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC X64_STORE_DISJOINT_CSTRING_BELOW THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[x64_empty_text; x64_colon_text; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[x64_call_sp; X64_W64_SUB_8] THEN
      MATCH_MP_TAC X64_STORE_DISJOINT_CSTRING_BELOW THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REFL_TAC];
    REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN
    CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    MP_TAC (SPEC `x64_out_tag (x64_regs d RDI)` X64_OUT_PREFIX_LEN_LE_8) THEN DISCH_TAC THEN
    SUBGOAL_THEN `LENGTH (if x64_out_why (x64_regs d RDI) = 0 then x64_empty_text else x64_colon_text) <= 2`
      ASSUME_TAC THENL
     [COND_CASES_TAC THEN REWRITE_TAC[x64_empty_text; x64_colon_text; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `8 + (2 + (200 + 1))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_ADD2 THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC LE_ADD2 THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[LE_ADD_RCANCEL]]];
      CONV_TAC NUM_REDUCE_CONV]]);;

(* ========================================================================= *)
(* GRAND END-TO-END ELF64 -> CHECKER -> TAIL -> GUARD -> PLT -> LIBC ->      *)
(* EXACT STDOUT BYTES ("accept\n") CAPSTONE:                                 *)
(* Starting directly at `main`'s `CALL ca_start` in the pinned 35-slot       *)
(* relocated ELF64 image with `elf_file_at f 10639 (x64_terminated "accept")`*)
(* -> real checker -> 10-step `main` tail -> 5-step `print_verdict` guard -> *)
(* 2-step accept arm -> `puts@PLT` -> GOT slot -> resolved libc `puts` ->    *)
(* executable `x64_formatted value s = SOME [97; 99; 99; 101; 112; 116; 10]` *)
(* = "accept\n" !!                                                           *)
(* ========================================================================= *)
let X64_PINNED_ELF_MAIN_ACCEPT_STDOUT_EXECUTION = prove
 (`!f text gap bias value old xs P d sp stackOld.
     ~(value X64_GOT_PUTS = value X64_GOT_PRINTF) /\
     elf_plt_output_file f text gap /\
     2642696 + bias <= sp /\
     sp + 384 < WORD64_MOD /\
     x64_sized_layout 1500476 xs /\
     x64_total_bytes xs <= 1132694 /\
     x64_closed_targets xs /\
     x64_decoded_rows x64_decode_at (x64_sized_labels 1500476 xs)
       (x64_text_image 1500476 text) 1500476 xs /\
     x64_dmem d = elf_install_image f bias elf_checker_relocations value old /\
     x64_regs d RSP = W64 (sp + 8) /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME stackOld /\
     (!x y.
        P x /\ x64_state_overlay (x64_text_image (1500476 + bias) text) x y ==>
        x64_pc y = x64_return_pc bias /\
        x64_regs (x64_machine y) RSP = W64 (sp + 8) /\
        x64_regs (x64_machine y) RAX = CHECKER_ACCEPT /\
        x64_regs (x64_machine y) RDX = W64 0 /\
        x64_bytes_at (x64_dmem (x64_machine y)) (x64_return_pc bias) (x64_entry_window gap) /\
        x64_output_loaded (x64_dmem (x64_machine y)) bias /\
        (?v0 v1 v2 v3 v4 v5.
           x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 336)) = SOME v0 /\
           x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 344)) = SOME v1 /\
           x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 352)) = SOME v2 /\
           x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 360)) = SOME v3 /\
           x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 368)) = SOME v4 /\
           x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 376)) = SOME v5) /\
        (!branch.
           x64_regs branch RDI = CHECKER_ACCEPT /\
           x64_regs branch RSI = W64 0 /\
           x64_regs branch RSP = W64 (sp + 376) ==>
           x64_output_loaded (x64_dmem branch) bias /\
           x64_plt_loaded bias value (x64_dmem branch) /\
           x64_cstring (x64_dmem branch) (W64 (10639 + bias)) x64_accept_text /\
           (?slotOld. x64_load 8 (x64_dmem branch) (x64_call_sp branch) = SOME slotOld))) /\
     x64_ev (x64_sized_exec (1500476 + bias) xs) P
       (MK_x64_state
          (x64_hidden (x64_text_image (1500476 + bias) text)
             (x64_call_state d (x64_return_pc bias)))
          (x64_start_pc bias)) ==>
     x64_terminates x64_plt_step
       (\s. x64_pc s = value X64_GOT_PUTS /\
            x64_formatted value s = SOME [97; 99; 99; 101; 112; 116; 10])
       (MK_x64_state d (x64_call_pc bias))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `2642696 + bias <= sp + 368 /\ (sp + 368) + 8 < WORD64_MOD`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[LE_ADD];
      REWRITE_TAC[GSYM ADD_ASSOC] THEN
      SUBGOAL_THEN `368 + 8 = 376` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 384` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_PINNED_ELF_MAIN_ACCEPT_LIBC_EXECUTION THEN
  MAP_EVERY EXISTS_TAC
    [`f:elf_file`; `text:byte8 list`; `gap:byte8 list`; `value:num->word64`;
     `old:word64->byte8 option`; `xs:(x64_dir#num) list`; `P:x64_state->bool`;
     `sp:num`; `stackOld:num`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `x:x64_state` THEN X_GEN_TAC `y:x64_state` THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`x:x64_state`; `y:x64_state`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `branch:x64_data` THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `branch:x64_data`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  BETA_TAC THEN REWRITE_TAC[x64_pc; X64_GOT_PUTS] THEN
  MATCH_MP_TAC X64_FORMATTED_EXACT_BYTES THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_output_invocation] THEN DISJ1_TAC THEN
    REWRITE_TAC[x64_output_inv_puts; x64_output_arg; x64_pc; x64_machine; X64_GOT_PUTS] THEN
    EXISTS_TAC `x64_accept_text` THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x64_call_state; x64_call_sp; X64_DMEM_SET_REG; X64_DMEM_SET_MEM;
                  X64_REGS_SET_REG; X64_REGS_SET_MEM; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `w64_sub (W64 (sp + 376)) (W64 8) = W64 (sp + 368)` SUBST1_TAC THENL
       [SUBGOAL_THEN `sp + 376 = (sp + 368) + 8` SUBST1_TAC THENL
         [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
          REWRITE_TAC[X64_W64_SUB_8]];
        ALL_TAC] THEN
      MATCH_MP_TAC X64_STORE_DISJOINT_CSTRING_BELOW THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[x64_accept_text; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[x64_accept_text; APPEND]];
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_numeric_output_format_theorems =
 [ "X64_CSTRING_NIL", X64_CSTRING_NIL;
   "X64_CSTRING_CONS", X64_CSTRING_CONS;
   "X64_C_READ_EXACT", X64_C_READ_EXACT;
   "X64_PRINTF_LITERAL", X64_PRINTF_LITERAL;
   "X64_PRINTF_TWO_STRINGS", X64_PRINTF_TWO_STRINGS;
   "X64_DECIMAL_20_1", X64_DECIMAL_20_1;
   "X64_PRINTF_UNSIGNED_ONE", X64_PRINTF_UNSIGNED_ONE;
   "X64_FORMATTED_EXACT_BYTES", X64_FORMATTED_EXACT_BYTES;
   "X64_ACCEPT_VALID", X64_ACCEPT_VALID;
   "X64_EXHAUST_VALID", X64_EXHAUST_VALID;
   "X64_OK_VALID", X64_OK_VALID;
   "X64_EMPTY_VALID", X64_EMPTY_VALID;
   "X64_COLON_VALID", X64_COLON_VALID;
   "X64_REJECT_NO_PCT", X64_REJECT_NO_PCT;
   "X64_DECLINE_NO_PCT", X64_DECLINE_NO_PCT;
   "X64_ERROR_NO_PCT", X64_ERROR_NO_PCT;
   "X64_OUT_PREFIX_NO_PCT", X64_OUT_PREFIX_NO_PCT;
   "X64_OUT_PREFIX_LEN_LE_8", X64_OUT_PREFIX_LEN_LE_8;
   "X64_SIGNED_REASON_PTR", X64_SIGNED_REASON_PTR;
   "X64_STORE_DISJOINT_CSTRING_BELOW", X64_STORE_DISJOINT_CSTRING_BELOW;
   "X64_PLT_ACCEPT_FORMATTED", X64_PLT_ACCEPT_FORMATTED;
   "X64_PLT_RESOURCE_FORMATTED", X64_PLT_RESOURCE_FORMATTED;
   "X64_PLT_OK_FORMATTED", X64_PLT_OK_FORMATTED;
   "X64_PLT_TAGGED_FORMATTED", X64_PLT_TAGGED_FORMATTED;
   "X64_PINNED_ELF_MAIN_ACCEPT_STDOUT_EXECUTION", X64_PINNED_ELF_MAIN_ACCEPT_STDOUT_EXECUTION ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 numeric output format theorem: " ^ name);
      Printf.printf "[X64 NUMERIC OUTPUT FORMAT VERIFIED] %s\n%!" name)
    x64_numeric_output_format_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_numeric_output_format";;
