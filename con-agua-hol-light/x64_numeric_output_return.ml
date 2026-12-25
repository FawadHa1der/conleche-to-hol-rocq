(* ========================================================================= *)
(* x64_numeric_output_return.ml: Faithful HOL Light port of                  *)
(* `X64OutputExecution.v`, `X64OutputBytes.v`, `X64OutputSteps.v`,           *)
(* `X64OutputPaths.v` (accept path), `X64OutputReturn.v`, and                *)
(* `AguaLELFOutput.v` over genuine fixed-width `word64`/`byte8` and the      *)
(* concrete label-free x86-64 byte machine.                                  *)
(*                                                                           *)
(* Proves (36 zero-MESON theorems):                                          *)
(*   - Part 1 (`X64OutputExecution.v`): extended scalar decoder              *)
(*     (`x64_extra`, `x64_decode_extra`, `x64_run_extra`, `x64_output_step`) *)
(*     preserving every `x64_numeric_step` and `x64_terminates` derivation   *)
(*     (`X64_OUTPUT_STEP_MONO`, `X64_OUTPUT_STEP_LIFT`,                      *)
(*     `X64_OUTPUT_TERMINATES_LIFT`).                                        *)
(*   - Part 2 (`X64OutputBytes.v`): exact 207-byte `x64_output_text`         *)
(*     (all 55 instruction rows at ELF offset 1495731 / VA `1499827 + bias`) *)
(*     with exact length (`X64_OUTPUT_TEXT_LENGTH`) and pinned 35-slot ELF   *)
(*     relocation preservation (`X64_ELF_EMBEDDED_OUTPUT_TEXT`).             *)
(*   - Part 3 (`X64OutputSteps.v` & `X64OutputReturn.v`): concrete byte      *)
(*     decoding & step execution for `LEA RDI,[RIP-1489231]` (`formatAccept`)*)
(*     -> `RDI = W64 (10639 + bias)`, `CALL puts@PLT` (`callAccept`) ->      *)
(*     `W64 (2633632 + bias)` pushing `W64 (1499875 + bias)`, `XOR EAX,EAX`  *)
(*     (`clearAccept`), `MOV EAX, 1/2/3` (`statusReject`/`statusDecline`/    *)
(*     `statusError`), `POP RCX` (`restoreAccept`), `RET` (`returnAccept`),  *)
(*     `JMP +164` (`jumpOk`), `JMP +131` (`jumpResource`), plus all 6        *)
(*     concrete return epilogues (`X64_OUTPUT_RETURN_ACCEPT` -> `RAX = 0`,   *)
(*     `X64_OUTPUT_RETURN_REJECT` -> `RAX = 1`, `X64_OUTPUT_RETURN_DECLINE`  *)
(*     -> `RAX = 2`, `X64_OUTPUT_RETURN_ERROR` -> `RAX = 3`,                 *)
(*     `X64_OUTPUT_RETURN_OK_JUMP` -> `RAX = 3`,                             *)
(*     `X64_OUTPUT_RETURN_RESOURCE_JUMP` -> `RAX = 3`).                      *)
(*   - Part 4 (End-to-End ELF64 Accept Execution): `X64_OUTPUT_ACCEPT_CALL`  *)
(*     and `X64_PINNED_ELF_MAIN_ACCEPT_PLT_EXECUTION` executing from `main`'s*)
(*     `CALL ca_start` -> checker -> 10-step `main` tail -> 5-step           *)
(*     `print_verdict` guard -> 2-step `print_verdict` accept arm            *)
(*     (`LEA RDI, "accept"` + `CALL puts@PLT`), returning via                *)
(*     `X64_OUTPUT_RETURN_ACCEPT` with `RAX = W64 0`.                        *)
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
open Agua_checker_abi_result;;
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

(* ------------------------------------------------------------------------- *)
(* Part 1: Extended Scalar Decoder & Output Machine (`X64OutputExecution.v`) *)
(* ------------------------------------------------------------------------- *)
let x64_extra_INDUCT, x64_extra_RECURSION = define_type
  "x64_extra = XLeaRip reg16 word64
             | XTestSelf reg16
             | XZero32 reg16
             | XAnd32 reg16 word64
             | XCmp32 reg16 word64
             | XSignLoad reg16 x64_addr
             | XImm32 reg16 num";;

let x64_decode_extra_wide = new_definition
 `x64_decode_extra_wide (op:num) (xs:byte8 list) : (x64_extra # num) option =
    if op = 141 then
      match xs with
      | [] -> NONE
      | CONS b tail ->
          if U8 b < 64 /\ U8 b MOD 8 = 5 then
            match x64_reg_of (x64_middle_field (U8 b)), x64_signed_le_w64 4 tail with
            | SOME r, SOME delta -> SOME (XLeaRip r delta, 7)
            | _ -> NONE
          else NONE
    else if op = 133 then
      match x64_decode_rm 72 xs with
      | SOME (r, XReg q, w) -> if r = q then SOME (XTestSelf r, 3) else NONE
      | _ -> NONE
    else if op = 99 then
      match x64_decode_rm 72 xs with
      | SOME (r, XMem a, w) -> SOME (XSignLoad r a, w + 2)
      | _ -> NONE
    else NONE`;;

let x64_decode_extra_narrow = new_definition
 `x64_decode_extra_narrow (op:num) (xs:byte8 list) : (x64_extra # num) option =
    if op = 49 then
      match x64_decode_rm 0 xs with
      | SOME (r, XReg q, w) -> if r = q then SOME (XZero32 r, 2) else NONE
      | _ -> NONE
    else if op = 131 then
      match x64_decode_rm 0 xs, x64_signed_le_w64 1 (x64_drop 1 xs) with
      | SOME (RSP, XReg r, w), SOME z -> SOME (XAnd32 r z, 3)
      | SOME (RDI, XReg r, w), SOME z -> SOME (XCmp32 r z, 3)
      | _ -> NONE
    else if 184 <= op /\ op < 192 then
      match x64_reg_of (op - 184), x64_unsigned_le 4 xs with
      | SOME r, SOME z -> SOME (XImm32 r z, 5)
      | _ -> NONE
    else NONE`;;

let x64_decode_extra = new_definition
 `x64_decode_extra (xs:byte8 list) : (x64_extra # num) option =
    match xs with
    | [] -> NONE
    | CONS h tail ->
        if U8 h = 72 then
          match tail with
          | [] -> NONE
          | CONS op more -> x64_decode_extra_wide (U8 op) more
        else x64_decode_extra_narrow (U8 h) tail`;;

let x64_lo32 = new_definition
 `x64_lo32 (v:num) : num = v MOD 4294967296`;;

let x64_flags32 = new_definition
 `x64_flags32 (v:num) (c:bool) (a:bool) (ov:bool) : x64_flags =
    MK_flags c (bit_parity_n 8 v) a (v = 0) (2147483648 <= v MOD 4294967296) ov`;;

let x64_cmp_flags32 = new_definition
 `x64_cmp_flags32 (x:num) (y:num) : x64_flags =
    let v = x64_lo32 (x + (4294967296 - y MOD 4294967296)) in
    let sx = 2147483648 <= x MOD 4294967296 in
    let sy = 2147483648 <= y MOD 4294967296 in
    let sv = 2147483648 <= v in
    x64_flags32 v (x < y) (x MOD 16 < y MOD 16) (~(sx <=> sy) /\ ~(sv <=> sx))`;;

let x64_narrow_result = new_definition
 `x64_narrow_result (d:x64_data) (r:reg16) (v:num) (af:bool) : x64_data =
    x64_set_reg (x64_set_flags d (x64_flags32 v F af F)) r (W64 v)`;;

let x64_sign32_w64 = new_definition
 `x64_sign32_w64 (v:num) : word64 =
    let lo = x64_lo32 v in
    if lo < 2147483648 then W64 lo else W64 ((WORD64_MOD - 4294967296) + lo)`;;

let x64_run_extra_all = new_recursive_definition x64_extra_RECURSION
 `(!d n r delta P.
    x64_run_extra_all d n (XLeaRip r delta) P <=>
      P (MK_x64_state (x64_set_reg d r (w64_add n delta)) n)) /\
  (!d n r P.
    x64_run_extra_all d n (XTestSelf r) P <=>
      !af. P (MK_x64_state (x64_set_flags d (x64_flags_from_result (x64_regs d r) F af F)) n)) /\
  (!d n r P.
    x64_run_extra_all d n (XZero32 r) P <=>
      !af. P (MK_x64_state (x64_narrow_result d r 0 af) n)) /\
  (!d n r z P.
    x64_run_extra_all d n (XAnd32 r z) P <=>
      let v = U64 (w64_and (W64 (x64_lo32 (U64 (x64_regs d r)))) (W64 (x64_lo32 (U64 z)))) in
      !af. P (MK_x64_state (x64_narrow_result d r v af) n)) /\
  (!d n r z P.
    x64_run_extra_all d n (XCmp32 r z) P <=>
      P (MK_x64_state
           (x64_set_flags d (x64_cmp_flags32 (x64_lo32 (U64 (x64_regs d r))) (x64_lo32 (U64 z)))) n)) /\
  (!d n r a P.
    x64_run_extra_all d n (XSignLoad r a) P <=>
      x64_read_mem_all 4 d (x64_eval_addr d a)
        (\v d'. P (MK_x64_state (x64_set_reg d' r (x64_sign32_w64 (U64 v))) n))) /\
  (!d n r z P.
    x64_run_extra_all d n (XImm32 r z) P <=>
      P (MK_x64_state (x64_set_reg d r (W64 (x64_lo32 z))) n))`;;

let x64_output_step = new_definition
 `x64_output_step (P:x64_state->bool) (s:x64_state) : bool =
    let p = x64_pc s in
    let d = x64_machine s in
    let xs = x64_current_bytes (x64_dmem d) p 15 in
    match x64_numeric_decode p xs with
    | SOME (ins, width) ->
        let n = w64_offset p width in
        x64_interp_all (\sym. x64_numeric_target p xs) n ins d
          (\t. P (MK_x64_state t n)) (\q t. P (MK_x64_state t q))
    | NONE ->
        match x64_decode_extra xs with
        | SOME (op, width) -> x64_run_extra_all d (w64_offset p width) op P
        | NONE -> F`;;

let X64_RUN_EXTRA_MONO = prove
 (`!op d n P Q.
     (!t. P t ==> Q t) /\ x64_run_extra_all d n op P ==> x64_run_extra_all d n op Q`,
  MATCH_MP_TAC x64_extra_INDUCT THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[x64_run_extra_all; LET_DEF; LET_END_DEF] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REPEAT GEN_TAC THEN REWRITE_TAC[x64_run_extra_all; LET_DEF; LET_END_DEF] THEN
    STRIP_TAC THEN X_GEN_TAC `af:bool` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM (fun h -> ACCEPT_TAC (SPEC `af:bool` h));
    REPEAT GEN_TAC THEN REWRITE_TAC[x64_run_extra_all; LET_DEF; LET_END_DEF] THEN
    STRIP_TAC THEN X_GEN_TAC `af:bool` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM (fun h -> ACCEPT_TAC (SPEC `af:bool` h));
    REPEAT GEN_TAC THEN REWRITE_TAC[x64_run_extra_all; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    STRIP_TAC THEN X_GEN_TAC `af:bool` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM (fun h -> ACCEPT_TAC (SPEC `af:bool` h));
    REPEAT GEN_TAC THEN REWRITE_TAC[x64_run_extra_all; LET_DEF; LET_END_DEF] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `r:reg16` THEN X_GEN_TAC `a:x64_addr` THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[x64_run_extra_all; x64_read_mem_all; LET_DEF; LET_END_DEF] THEN
    DISJ_CASES_THEN2
      (fun h -> REWRITE_TAC[h])
      (CHOOSE_THEN (fun h -> REWRITE_TAC[h] THEN BETA_TAC THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC))
      (ISPEC `x64_load 4 (x64_dmem d) (x64_eval_addr d a)` (cases "option"));
    REPEAT GEN_TAC THEN REWRITE_TAC[x64_run_extra_all; LET_DEF; LET_END_DEF] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_OUTPUT_STEP_MONO = prove
 (`!P Q. (!s. P s ==> Q s) ==> (!s. x64_output_step P s ==> x64_output_step Q s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `s:x64_state` THEN
  REWRITE_TAC[x64_output_step; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  DISJ_CASES_THEN2
    (fun h -> REWRITE_TAC[h] THEN
      DISJ_CASES_THEN2
        (fun h2 -> REWRITE_TAC[h2])
        (X_CHOOSE_THEN `p:x64_extra#num` (fun h2 -> REWRITE_TAC[h2] THEN
          STRUCT_CASES_TAC (ISPEC `p:x64_extra#num` PAIR_SURJECTIVE) THEN
          REWRITE_TAC[] THEN DISCH_TAC THEN
          MATCH_MP_TAC X64_RUN_EXTRA_MONO THEN EXISTS_TAC `P:x64_state->bool` THEN
          ASM_REWRITE_TAC[]))
        (ISPEC `x64_decode_extra (x64_current_bytes (x64_dmem (x64_machine s)) (x64_pc s) 15)`
          (cases "option")))
    (X_CHOOSE_THEN `p:x64_instr#num` (fun h -> REWRITE_TAC[h] THEN
      STRUCT_CASES_TAC (ISPEC `p:x64_instr#num` PAIR_SURJECTIVE) THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      DISCH_TAC THEN
      MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] X64_INTERP_ALL_MONO) THEN
      MAP_EVERY EXISTS_TAC
        [`\t:x64_data. (P:x64_state->bool) (MK_x64_state t (w64_offset (x64_pc s) y))`;
         `\q:word64. \t:x64_data. (P:x64_state->bool) (MK_x64_state t q)`] THEN
      BETA_TAC THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `t:x64_data` THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `q:word64` THEN X_GEN_TAC `t:x64_data` THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC]))
    (ISPEC `x64_numeric_decode (x64_pc s) (x64_current_bytes (x64_dmem (x64_machine s)) (x64_pc s) 15)`
      (cases "option")));;

let X64_OUTPUT_STEP_LIFT = prove
 (`!P s.
     x64_numeric_step x64_numeric_decode x64_numeric_target P s ==>
     x64_output_step P s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_numeric_step; x64_output_step; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  DISJ_CASES_THEN2
    (fun h -> REWRITE_TAC[h])
    (X_CHOOSE_THEN `p:x64_instr#num` (fun h -> REWRITE_TAC[h] THEN
      STRUCT_CASES_TAC (ISPEC `p:x64_instr#num` PAIR_SURJECTIVE) THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      DISCH_THEN ACCEPT_TAC))
    (ISPEC `x64_numeric_decode (x64_pc s) (x64_current_bytes (x64_dmem (x64_machine s)) (x64_pc s) 15)`
      (cases "option")));;

let X64_OUTPUT_TERMINATES_LIFT = prove
 (`!P s.
     x64_terminates (x64_numeric_step x64_numeric_decode x64_numeric_target) P s ==>
     x64_terminates x64_output_step P s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_terminates] THEN
  DISCH_THEN (fun hp ->
    X_GEN_TAC `R:x64_state->bool` THEN
    DISCH_THEN (fun hr ->
      MATCH_MP_TAC hp THEN CONJ_TAC THENL
       [ACCEPT_TAC (CONJUNCT1 hr);
        X_GEN_TAC `u:x64_state` THEN DISCH_TAC THEN
        MATCH_MP_TAC (CONJUNCT2 hr) THEN
        MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN FIRST_ASSUM ACCEPT_TAC])));;

(* ------------------------------------------------------------------------- *)
(* Part 2: Exact 207-Byte `print_verdict` Post-Guard Image (`X64OutputBytes`)*)
(* ------------------------------------------------------------------------- *)
let x64_out_compare_resource = new_definition `x64_out_compare_resource : byte8 list = MAP B8 [72; 131; 254; 1]`;;
let x64_out_branch_resource = new_definition `x64_out_branch_resource : byte8 list = MAP B8 [116; 46]`;;
let x64_out_test_status = new_definition `x64_out_test_status : byte8 list = MAP B8 [72; 133; 246]`;;
let x64_out_branch_tagged = new_definition `x64_out_branch_tagged : byte8 list = MAP B8 [117; 58]`;;
let x64_out_format_ok = new_definition `x64_out_format_ok : byte8 list = MAP B8 [72; 141; 5; 164; 47; 233; 255]`;;
let x64_out_value_arg = new_definition `x64_out_value_arg : byte8 list = MAP B8 [72; 137; 254]`;;
let x64_out_format_arg = new_definition `x64_out_format_arg : byte8 list = MAP B8 [72; 137; 199]`;;
let x64_out_clear_ok = new_definition `x64_out_clear_ok : byte8 list = MAP B8 [49; 192]`;;
let x64_out_call_ok = new_definition `x64_out_call_ok : byte8 list = MAP B8 [232; 30; 76; 17; 0]`;;
let x64_out_jump_ok = new_definition `x64_out_jump_ok : byte8 list = MAP B8 [233; 164; 0; 0; 0]`;;
let x64_out_format_accept = new_definition `x64_out_format_accept : byte8 list = MAP B8 [72; 141; 61; 177; 70; 233; 255]`;;
let x64_out_call_accept = new_definition `x64_out_call_accept : byte8 list = MAP B8 [232; 189; 76; 17; 0]`;;
let x64_out_clear_accept = new_definition `x64_out_clear_accept : byte8 list = MAP B8 [49; 192]`;;
let x64_out_restore_accept = new_definition `x64_out_restore_accept : byte8 list = [B8 89]`;;
let x64_out_return_accept = new_definition `x64_out_return_accept : byte8 list = [B8 195]`;;
let x64_out_format_resource = new_definition `x64_out_format_resource : byte8 list = MAP B8 [72; 141; 61; 80; 72; 233; 255]`;;
let x64_out_call_resource = new_definition `x64_out_call_resource : byte8 list = MAP B8 [232; 173; 76; 17; 0]`;;
let x64_out_jump_resource = new_definition `x64_out_jump_resource : byte8 list = MAP B8 [233; 131; 0; 0; 0]`;;
let x64_out_copy_code = new_definition `x64_out_copy_code : byte8 list = MAP B8 [137; 248]`;;
let x64_out_mask_code = new_definition `x64_out_mask_code : byte8 list = MAP B8 [131; 224; 3]`;;
let x64_out_copy_reason = new_definition `x64_out_copy_reason : byte8 list = MAP B8 [72; 137; 249]`;;
let x64_out_shift_reason = new_definition `x64_out_shift_reason : byte8 list = MAP B8 [72; 193; 233; 2]`;;
let x64_out_compare_reason = new_definition `x64_out_compare_reason : byte8 list = MAP B8 [72; 129; 255; 127; 2; 0; 0]`;;
let x64_out_branch_unknown = new_definition `x64_out_branch_unknown : byte8 list = MAP B8 [119; 16]`;;
let x64_out_reason_table = new_definition `x64_out_reason_table : byte8 list = MAP B8 [72; 141; 53; 208; 77; 255; 255]`;;
let x64_out_sign_offset = new_definition `x64_out_sign_offset : byte8 list = MAP B8 [72; 99; 20; 142]`;;
let x64_out_add_table = new_definition `x64_out_add_table : byte8 list = MAP B8 [72; 1; 242]`;;
let x64_out_jump_message = new_definition `x64_out_jump_message : byte8 list = MAP B8 [235; 7]`;;
let x64_out_unknown_ptr = new_definition `x64_out_unknown_ptr : byte8 list = MAP B8 [72; 141; 21; 245; 61; 233; 255]`;;
let x64_out_test_reason = new_definition `x64_out_test_reason : byte8 list = MAP B8 [72; 133; 201]`;;
let x64_out_empty_ptr = new_definition `x64_out_empty_ptr : byte8 list = MAP B8 [72; 141; 13; 144; 45; 233; 255]`;;
let x64_out_separator_ptr = new_definition `x64_out_separator_ptr : byte8 list = MAP B8 [72; 141; 53; 19; 72; 233; 255]`;;
let x64_out_select_separator = new_definition `x64_out_select_separator : byte8 list = MAP B8 [72; 15; 68; 241]`;;
let x64_out_compare_decline = new_definition `x64_out_compare_decline : byte8 list = MAP B8 [131; 248; 2]`;;
let x64_out_branch_decline = new_definition `x64_out_branch_decline : byte8 list = MAP B8 [116; 26]`;;
let x64_out_compare_reject = new_definition `x64_out_compare_reject : byte8 list = MAP B8 [131; 248; 1]`;;
let x64_out_branch_error = new_definition `x64_out_branch_error : byte8 list = MAP B8 [117; 42]`;;
let x64_out_format_reject = new_definition `x64_out_format_reject : byte8 list = MAP B8 [72; 141; 61; 137; 44; 233; 255]`;;
let x64_out_clear_reject = new_definition `x64_out_clear_reject : byte8 list = MAP B8 [49; 192]`;;
let x64_out_call_reject = new_definition `x64_out_call_reject : byte8 list = MAP B8 [232; 159; 75; 17; 0]`;;
let x64_out_status_reject = new_definition `x64_out_status_reject : byte8 list = MAP B8 [184; 1; 0; 0; 0]`;;
let x64_out_restore_reject = new_definition `x64_out_restore_reject : byte8 list = [B8 89]`;;
let x64_out_return_reject = new_definition `x64_out_return_reject : byte8 list = [B8 195]`;;
let x64_out_format_decline = new_definition `x64_out_format_decline : byte8 list = MAP B8 [72; 141; 61; 180; 68; 233; 255]`;;
let x64_out_clear_decline = new_definition `x64_out_clear_decline : byte8 list = MAP B8 [49; 192]`;;
let x64_out_call_decline = new_definition `x64_out_call_decline : byte8 list = MAP B8 [232; 138; 75; 17; 0]`;;
let x64_out_status_decline = new_definition `x64_out_status_decline : byte8 list = MAP B8 [184; 2; 0; 0; 0]`;;
let x64_out_restore_decline = new_definition `x64_out_restore_decline : byte8 list = [B8 89]`;;
let x64_out_return_decline = new_definition `x64_out_return_decline : byte8 list = [B8 195]`;;
let x64_out_format_error = new_definition `x64_out_format_error : byte8 list = MAP B8 [72; 141; 61; 29; 45; 233; 255]`;;
let x64_out_clear_error = new_definition `x64_out_clear_error : byte8 list = MAP B8 [49; 192]`;;
let x64_out_call_error = new_definition `x64_out_call_error : byte8 list = MAP B8 [232; 117; 75; 17; 0]`;;
let x64_out_status_error = new_definition `x64_out_status_error : byte8 list = MAP B8 [184; 3; 0; 0; 0]`;;
let x64_out_restore_error = new_definition `x64_out_restore_error : byte8 list = [B8 89]`;;
let x64_out_return_error = new_definition `x64_out_return_error : byte8 list = [B8 195]`;;

(* Structured in exact ELF order (bytes 0..206 at 1499827 + bias) so every
   arm/epilogue slices cleanly via X64_BYTES_AT_APPEND with zero huge lists *)
let x64_output_pre_ok = new_definition
 `x64_output_pre_ok : byte8 list =
    APPEND x64_out_compare_resource
      (APPEND x64_out_branch_resource
        (APPEND x64_out_test_status
          (APPEND x64_out_branch_tagged
            (APPEND x64_out_format_ok
              (APPEND x64_out_value_arg
                (APPEND x64_out_format_arg
                  (APPEND x64_out_clear_ok x64_out_call_ok)))))))`;;

let x64_output_accept_arm = new_definition
 `x64_output_accept_arm : byte8 list =
    APPEND x64_out_format_accept
      (APPEND x64_out_call_accept
        (APPEND x64_out_clear_accept
          (APPEND x64_out_restore_accept x64_out_return_accept)))`;;

let x64_output_resource_pre = new_definition
 `x64_output_resource_pre : byte8 list =
    APPEND x64_out_format_resource x64_out_call_resource`;;

let x64_output_tagged_mid = new_definition
 `x64_output_tagged_mid : byte8 list =
    APPEND x64_out_copy_code
      (APPEND x64_out_mask_code
        (APPEND x64_out_copy_reason
          (APPEND x64_out_shift_reason
            (APPEND x64_out_compare_reason
              (APPEND x64_out_branch_unknown
                (APPEND x64_out_reason_table
                  (APPEND x64_out_sign_offset
                    (APPEND x64_out_add_table
                      (APPEND x64_out_jump_message
                        (APPEND x64_out_unknown_ptr
                          (APPEND x64_out_test_reason
                            (APPEND x64_out_empty_ptr
                              (APPEND x64_out_separator_ptr
                                (APPEND x64_out_select_separator
                                  (APPEND x64_out_compare_decline
                                    (APPEND x64_out_branch_decline
                                      (APPEND x64_out_compare_reject
                                        (APPEND x64_out_branch_error
                                          (APPEND x64_out_format_reject
                                            (APPEND x64_out_clear_reject
                                              x64_out_call_reject))))))))))))))))))))`;;

let x64_output_reject_ret = new_definition
 `x64_output_reject_ret : byte8 list =
    APPEND x64_out_status_reject
      (APPEND x64_out_restore_reject x64_out_return_reject)`;;

let x64_output_decline_pre = new_definition
 `x64_output_decline_pre : byte8 list =
    APPEND x64_out_format_decline
      (APPEND x64_out_clear_decline x64_out_call_decline)`;;

let x64_output_decline_ret = new_definition
 `x64_output_decline_ret : byte8 list =
    APPEND x64_out_status_decline
      (APPEND x64_out_restore_decline x64_out_return_decline)`;;

let x64_output_error_pre = new_definition
 `x64_output_error_pre : byte8 list =
    APPEND x64_out_format_error
      (APPEND x64_out_clear_error x64_out_call_error)`;;

let x64_output_error_ret = new_definition
 `x64_output_error_ret : byte8 list =
    APPEND x64_out_status_error
      (APPEND x64_out_restore_error x64_out_return_error)`;;

let x64_output_text = new_definition
 `x64_output_text : byte8 list =
    APPEND x64_output_pre_ok
      (APPEND x64_out_jump_ok
        (APPEND x64_output_accept_arm
          (APPEND x64_output_resource_pre
            (APPEND x64_out_jump_resource
              (APPEND x64_output_tagged_mid
                (APPEND x64_output_reject_ret
                  (APPEND x64_output_decline_pre
                    (APPEND x64_output_decline_ret
                      (APPEND x64_output_error_pre
                        x64_output_error_ret)))))))))`;;

let x64_output_loaded = new_definition
 `x64_output_loaded (m:word64->byte8 option) (bias:num) : bool =
    x64_bytes_at m (W64 (1499827 + bias)) x64_output_text`;;

let X64_LEN_OUTPUT_PRE_OK = prove
 (`LENGTH x64_output_pre_ok = 31`,
  REWRITE_TAC[x64_output_pre_ok; x64_out_compare_resource; x64_out_branch_resource;
              x64_out_test_status; x64_out_branch_tagged; x64_out_format_ok;
              x64_out_value_arg; x64_out_format_arg; x64_out_clear_ok; x64_out_call_ok;
              LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_LEN_OUT_JUMP_OK = prove
 (`LENGTH x64_out_jump_ok = 5`,
  REWRITE_TAC[x64_out_jump_ok; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_LEN_OUTPUT_ACCEPT_ARM = prove
 (`LENGTH x64_output_accept_arm = 16`,
  REWRITE_TAC[x64_output_accept_arm; x64_out_format_accept; x64_out_call_accept;
              x64_out_clear_accept; x64_out_restore_accept; x64_out_return_accept;
              LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_LEN_OUTPUT_RESOURCE_PRE = prove
 (`LENGTH x64_output_resource_pre = 12`,
  REWRITE_TAC[x64_output_resource_pre; x64_out_format_resource; x64_out_call_resource;
              LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_LEN_OUT_JUMP_RESOURCE = prove
 (`LENGTH x64_out_jump_resource = 5`,
  REWRITE_TAC[x64_out_jump_resource; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_LEN_OUTPUT_TAGGED_MID = prove
 (`LENGTH x64_output_tagged_mid = 89`,
  REWRITE_TAC[x64_output_tagged_mid; x64_out_copy_code; x64_out_mask_code;
              x64_out_copy_reason; x64_out_shift_reason; x64_out_compare_reason;
              x64_out_branch_unknown; x64_out_reason_table; x64_out_sign_offset;
              x64_out_add_table; x64_out_jump_message; x64_out_unknown_ptr;
              x64_out_test_reason; x64_out_empty_ptr; x64_out_separator_ptr;
              x64_out_select_separator; x64_out_compare_decline; x64_out_branch_decline;
              x64_out_compare_reject; x64_out_branch_error; x64_out_format_reject;
              x64_out_clear_reject; x64_out_call_reject;
              LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_LEN_OUTPUT_REJECT_RET = prove
 (`LENGTH x64_output_reject_ret = 7`,
  REWRITE_TAC[x64_output_reject_ret; x64_out_status_reject; x64_out_restore_reject;
              x64_out_return_reject; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_LEN_OUTPUT_DECLINE_PRE = prove
 (`LENGTH x64_output_decline_pre = 14`,
  REWRITE_TAC[x64_output_decline_pre; x64_out_format_decline; x64_out_clear_decline;
              x64_out_call_decline; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_LEN_OUTPUT_DECLINE_RET = prove
 (`LENGTH x64_output_decline_ret = 7`,
  REWRITE_TAC[x64_output_decline_ret; x64_out_status_decline; x64_out_restore_decline;
              x64_out_return_decline; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_LEN_OUTPUT_ERROR_PRE = prove
 (`LENGTH x64_output_error_pre = 14`,
  REWRITE_TAC[x64_output_error_pre; x64_out_format_error; x64_out_clear_error;
              x64_out_call_error; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_LEN_OUTPUT_ERROR_RET = prove
 (`LENGTH x64_output_error_ret = 7`,
  REWRITE_TAC[x64_output_error_ret; x64_out_status_error; x64_out_restore_error;
              x64_out_return_error; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_OUTPUT_TEXT_LENGTH = prove
 (`LENGTH x64_output_text = 207`,
  REWRITE_TAC[x64_output_text; LENGTH_APPEND;
              X64_LEN_OUTPUT_PRE_OK; X64_LEN_OUT_JUMP_OK; X64_LEN_OUTPUT_ACCEPT_ARM;
              X64_LEN_OUTPUT_RESOURCE_PRE; X64_LEN_OUT_JUMP_RESOURCE;
              X64_LEN_OUTPUT_TAGGED_MID; X64_LEN_OUTPUT_REJECT_RET;
              X64_LEN_OUTPUT_DECLINE_PRE; X64_LEN_OUTPUT_DECLINE_RET;
              X64_LEN_OUTPUT_ERROR_PRE; X64_LEN_OUTPUT_ERROR_RET] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_OUTPUT_TEXT = prove
 (`!f bias value old.
     elf_file_at f 1495731 x64_output_text /\
     2642696 + bias < WORD64_MOD ==>
     x64_output_loaded (elf_install_image f bias elf_checker_relocations value old) bias`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[x64_output_loaded] THEN
  SUBGOAL_THEN `W64 (1499827 + bias) = W64 ((1495731 + 4096) + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[X64_OUTPUT_TEXT_LENGTH] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* Reusable site-offset helper *)
let X64_W64_SITE_OFFSET = prove
 (`!a bias k. w64_offset (W64 (a + bias)) k = W64 ((a + k) + bias)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[X64_W64_OFFSET_W64] THEN AP_TERM_TAC THEN
  W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w)));;

let X64_OUTPUT_LOADED_SLICES = prove
 (`!m bias.
     x64_output_loaded m bias ==>
     x64_bytes_at m (W64 (1499858 + bias)) x64_out_jump_ok /\
     x64_bytes_at m (W64 (1499863 + bias)) x64_output_accept_arm /\
     x64_bytes_at m (W64 (1499891 + bias)) x64_out_jump_resource /\
     x64_bytes_at m (W64 (1499985 + bias)) x64_output_reject_ret /\
     x64_bytes_at m (W64 (1500006 + bias)) x64_output_decline_ret /\
     x64_bytes_at m (W64 (1500027 + bias)) x64_output_error_ret`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_output_loaded; x64_output_text; X64_BYTES_AT_APPEND; X64_W64_OFFSET_ADD;
              X64_W64_SITE_OFFSET;
              X64_LEN_OUTPUT_PRE_OK; X64_LEN_OUT_JUMP_OK; X64_LEN_OUTPUT_ACCEPT_ARM;
              X64_LEN_OUTPUT_RESOURCE_PRE; X64_LEN_OUT_JUMP_RESOURCE;
              X64_LEN_OUTPUT_TAGGED_MID; X64_LEN_OUTPUT_REJECT_RET;
              X64_LEN_OUTPUT_DECLINE_PRE; X64_LEN_OUTPUT_DECLINE_RET;
              X64_LEN_OUTPUT_ERROR_PRE] THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 3: Concrete Byte Decoding for Output & Return Instructions           *)
(* ------------------------------------------------------------------------- *)
let out_num_none_tac =
  REWRITE_TAC[x64_numeric_decode; MAP; APPEND] THEN
  step_eval [x64_decode_at] THEN
  step_eval [x64_decode_prefixed; x64_decode_wide; x64_relative_cond] THEN
  step_eval [x64_decode_move; x64_decode_alu; x64_decode_stack; x64_alu_opcode] THEN
  step_eval [x64_alu_registers; x64_alu_group; x64_decode_rm; x64_rex_field;
             x64_middle_field; x64_reg_of; x64_decode_cond] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN
  REWRITE_TAC[] THEN
  step_eval [x64_decode_base; x64_widen];;

let out_extra_eval_tac =
  REWRITE_TAC[x64_decode_extra; MAP; APPEND] THEN
  step_eval [x64_decode_extra_wide; x64_decode_extra_narrow] THEN
  step_eval [x64_decode_rm; x64_rex_field; x64_middle_field; x64_reg_of] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN
  REWRITE_TAC[] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[];;

let X64_DECODE_NUM_FORMAT_ACCEPT_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_format_accept tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_format_accept] THEN out_num_none_tac);;

let X64_DECODE_EXTRA_FORMAT_ACCEPT = prove
 (`!tail.
     x64_decode_extra (APPEND x64_out_format_accept tail) =
     SOME (XLeaRip RDI (W64 (WORD64_MOD - 1489231)), 7)`,
  GEN_TAC THEN REWRITE_TAC[x64_out_format_accept] THEN
  out_extra_eval_tac THEN
  REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_DECODE_CALL_ACCEPT_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_out_call_accept tail) =
     w64_add (w64_offset p 5) (W64 1133757)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_out_call_accept; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_CALL_ACCEPT = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_call_accept tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_out_call_accept; MAP; APPEND] THEN
  step_eval [x64_decode_at] THEN
  step_eval [x64_relative] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 232) (CONS (B8 189) (CONS (B8 76) (CONS (B8 17) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 1133757)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_out_call_accept; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_DECODE_CALL_ACCEPT_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_NUM_CLEAR_ACCEPT_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_clear_accept tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_clear_accept] THEN out_num_none_tac);;

let X64_DECODE_EXTRA_CLEAR_ACCEPT = prove
 (`!tail. x64_decode_extra (APPEND x64_out_clear_accept tail) = SOME (XZero32 RAX, 2)`,
  GEN_TAC THEN REWRITE_TAC[x64_out_clear_accept] THEN out_extra_eval_tac);;

let X64_DECODE_POP_RCX = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_restore_accept tail) = SOME (XPop (XReg RCX), 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_restore_accept] THEN tail_decode_eval_tac);;

let X64_DECODE_RET_CALLER = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_return_accept tail) = SOME (XRet, 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_return_accept] THEN out_num_none_tac);;

let X64_DECODE_NUM_STATUS_REJECT_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_status_reject tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_status_reject] THEN out_num_none_tac);;

let X64_DECODE_EXTRA_STATUS_REJECT = prove
 (`!tail. x64_decode_extra (APPEND x64_out_status_reject tail) = SOME (XImm32 RAX 1, 5)`,
  GEN_TAC THEN REWRITE_TAC[x64_out_status_reject] THEN out_extra_eval_tac);;

let X64_DECODE_NUM_STATUS_DECLINE_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_status_decline tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_status_decline] THEN out_num_none_tac);;

let X64_DECODE_EXTRA_STATUS_DECLINE = prove
 (`!tail. x64_decode_extra (APPEND x64_out_status_decline tail) = SOME (XImm32 RAX 2, 5)`,
  GEN_TAC THEN REWRITE_TAC[x64_out_status_decline] THEN out_extra_eval_tac);;

let X64_DECODE_NUM_STATUS_ERROR_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_status_error tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_status_error] THEN out_num_none_tac);;

let X64_DECODE_EXTRA_STATUS_ERROR = prove
 (`!tail. x64_decode_extra (APPEND x64_out_status_error tail) = SOME (XImm32 RAX 3, 5)`,
  GEN_TAC THEN REWRITE_TAC[x64_out_status_error] THEN out_extra_eval_tac);;

let X64_DECODE_JUMP_OK_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_out_jump_ok tail) =
     w64_add (w64_offset p 5) (W64 164)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_out_jump_ok; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_JUMP_OK = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_jump_ok tail) = SOME (XJump [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_out_jump_ok; MAP; APPEND] THEN
  step_eval [x64_decode_at] THEN step_eval [x64_relative] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 233) (CONS (B8 164) (CONS (B8 0) (CONS (B8 0) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 164)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_out_jump_ok; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_DECODE_JUMP_OK_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_JUMP_RESOURCE_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_out_jump_resource tail) =
     w64_add (w64_offset p 5) (W64 131)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_out_jump_resource; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_JUMP_RESOURCE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_jump_resource tail) = SOME (XJump [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_out_jump_resource; MAP; APPEND] THEN
  step_eval [x64_decode_at] THEN step_eval [x64_relative] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 233) (CONS (B8 131) (CONS (B8 0) (CONS (B8 0) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 131)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_out_jump_resource; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_DECODE_JUMP_RESOURCE_TARGET));
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: Concrete Return Epilogues & Accept PLT Call (`X64OutputReturn.v`) *)
(* ------------------------------------------------------------------------- *)
let x64_ret_data = new_definition
 `x64_ret_data (d:x64_data) = x64_set_reg d RSP (w64_add (x64_regs d RSP) (W64 8))`;;

let x64_stack_words = new_definition
 `x64_stack_words (d:x64_data) (target:word64) <=>
    (?v. x64_load 8 (x64_dmem d) (x64_regs d RSP) = SOME v) /\
    x64_load 8 (x64_dmem d) (w64_add (x64_regs d RSP) (W64 8)) = SOME (U64 target)`;;

let X64_OUTPUT_RET_STEP = prove
 (`!p d target P.
     x64_bytes_at (x64_dmem d) p x64_out_return_accept /\
     x64_load 8 (x64_dmem d) (x64_regs d RSP) = SOME (U64 target) /\
     P (MK_x64_state (x64_ret_data d) target) ==>
     x64_output_step P (MK_x64_state d p)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?rest. x64_current_bytes (x64_dmem d) p 15 = APPEND x64_out_return_accept rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_return_accept; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_RET_CALLER; x64_interp_all; x64_read_mem_all;
                  W64_U64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  MP_TAC (ASSUME `(P:x64_state->bool) (MK_x64_state (x64_ret_data d) target)`) THEN
  REWRITE_TAC[x64_ret_data]);;

let X64_OUTPUT_POP_RCX_RET_EXEC = prove
 (`!bias q d target statusWord Q.
     x64_bytes_at (x64_dmem d) (W64 (q + bias)) x64_out_restore_accept /\
     x64_bytes_at (x64_dmem d) (W64 ((q + 1) + bias)) x64_out_return_accept /\
     x64_regs d RAX = W64 statusWord /\
     x64_stack_words d target /\
     (!out.
        x64_regs out RAX = W64 statusWord /\
        x64_regs out RSP = w64_add (w64_add (x64_regs d RSP) (W64 8)) (W64 8) /\
        x64_dmem out = x64_dmem d ==>
        Q (MK_x64_state out target)) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (q + bias)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_stack_words] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (X_CHOOSE_THEN `v:num` ASSUME_TAC) ASSUME_TAC)
          ASSUME_TAC)))) THEN
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  MATCH_MP_TAC X64_NUMERIC_POP_STEP THEN
  MAP_EVERY EXISTS_TAC [`x64_out_restore_accept`; `RCX`; `1`; `U64 (x64_regs d RSP)`; `v:num`] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC (SPEC `W64 (q + bias)` X64_DECODE_POP_RCX);
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_out_restore_accept; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[W64_U64];
    ASM_REWRITE_TAC[W64_U64];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_RET_STEP THEN
  EXISTS_TAC `target:word64` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[X64_DMEM_SET_REG; X64_W64_SITE_OFFSET] THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"] THEN
    SUBGOAL_THEN `W64 (U64 (x64_regs d RSP) + 8) = w64_add (x64_regs d RSP) (W64 8)` SUBST1_TAC THENL
     [REWRITE_TAC[w64_add; U64_W64] THEN
      SUBGOAL_THEN `8 MOD WORD64_MOD = 8` SUBST1_TAC THENL
       [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; REFL_TAC];
      FIRST_ASSUM ACCEPT_TAC];
    MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `W64 (U64 (x64_regs d RSP) + 8) = w64_add (x64_regs d RSP) (W64 8)` SUBST1_TAC THENL
     [REWRITE_TAC[w64_add; U64_W64] THEN
      SUBGOAL_THEN `8 MOD WORD64_MOD = 8` SUBST1_TAC THENL
       [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; REFL_TAC];
      REFL_TAC]]);;

let X64_OUTPUT_RETURN_ACCEPT = prove
 (`!bias d target Q.
     x64_output_loaded (x64_dmem d) bias /\
     x64_stack_words d target /\
     (!out.
        x64_regs out RAX = W64 0 /\
        x64_regs out RSP = w64_add (w64_add (x64_regs d RSP) (W64 8)) (W64 8) /\
        x64_dmem out = x64_dmem d ==>
        Q (MK_x64_state out target)) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1499875 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (CONJUNCT1 (CONJUNCT2 (MATCH_MP X64_OUTPUT_LOADED_SLICES
    (ASSUME `x64_output_loaded (x64_dmem d) bias`)))) THEN
  REWRITE_TAC[x64_output_accept_arm; X64_BYTES_AT_APPEND; X64_W64_OFFSET_ADD; X64_W64_SITE_OFFSET;
              x64_out_format_accept; x64_out_call_accept; x64_out_clear_accept;
              x64_out_restore_accept; LENGTH_MAP; LENGTH] THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_out_clear_accept; GSYM x64_out_restore_accept] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN
    `?rest. x64_current_bytes (x64_dmem d) (W64 (1499875 + bias)) 15 =
            APPEND x64_out_clear_accept rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_clear_accept; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_CLEAR_ACCEPT_NONE; X64_DECODE_EXTRA_CLEAR_ACCEPT;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af:bool` THEN
  MATCH_MP_TAC X64_OUTPUT_POP_RCX_RET_EXEC THEN
  MAP_EVERY EXISTS_TAC [`target:word64`; `0`] THEN
  REWRITE_TAC[x64_narrow_result; x64_stack_words; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS;
              X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  MP_TAC (REWRITE_RULE[x64_stack_words] (ASSUME `x64_stack_words d target`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_OUTPUT_RETURN_REJECT = prove
 (`!bias d target Q.
     x64_output_loaded (x64_dmem d) bias /\
     x64_stack_words d target /\
     (!out.
        x64_regs out RAX = W64 1 /\
        x64_regs out RSP = w64_add (w64_add (x64_regs d RSP) (W64 8)) (W64 8) /\
        x64_dmem out = x64_dmem d ==>
        Q (MK_x64_state out target)) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1499985 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (MATCH_MP X64_OUTPUT_LOADED_SLICES
    (ASSUME `x64_output_loaded (x64_dmem d) bias`)))))) THEN
  REWRITE_TAC[x64_output_reject_ret; X64_BYTES_AT_APPEND; X64_W64_OFFSET_ADD; X64_W64_SITE_OFFSET;
              x64_out_status_reject; x64_out_restore_reject; x64_out_return_reject;
              LENGTH_MAP; LENGTH] THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_out_status_reject; GSYM x64_out_restore_accept; GSYM x64_out_return_accept] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN
    `?rest. x64_current_bytes (x64_dmem d) (W64 (1499985 + bias)) 15 =
            APPEND x64_out_status_reject rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_status_reject; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_STATUS_REJECT_NONE; X64_DECODE_EXTRA_STATUS_REJECT;
                  x64_run_extra_all; x64_lo32; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  MATCH_MP_TAC X64_OUTPUT_POP_RCX_RET_EXEC THEN
  MAP_EVERY EXISTS_TAC [`target:word64`; `1`] THEN
  REWRITE_TAC[x64_stack_words; X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  MP_TAC (REWRITE_RULE[x64_stack_words] (ASSUME `x64_stack_words d target`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_OUTPUT_RETURN_DECLINE = prove
 (`!bias d target Q.
     x64_output_loaded (x64_dmem d) bias /\
     x64_stack_words d target /\
     (!out.
        x64_regs out RAX = W64 2 /\
        x64_regs out RSP = w64_add (w64_add (x64_regs d RSP) (W64 8)) (W64 8) /\
        x64_dmem out = x64_dmem d ==>
        Q (MK_x64_state out target)) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1500006 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (MATCH_MP X64_OUTPUT_LOADED_SLICES
    (ASSUME `x64_output_loaded (x64_dmem d) bias`))))))) THEN
  REWRITE_TAC[x64_output_decline_ret; X64_BYTES_AT_APPEND; X64_W64_OFFSET_ADD; X64_W64_SITE_OFFSET;
              x64_out_status_decline; x64_out_restore_decline; x64_out_return_decline;
              LENGTH_MAP; LENGTH] THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_out_status_decline; GSYM x64_out_restore_accept; GSYM x64_out_return_accept] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN
    `?rest. x64_current_bytes (x64_dmem d) (W64 (1500006 + bias)) 15 =
            APPEND x64_out_status_decline rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_status_decline; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_STATUS_DECLINE_NONE; X64_DECODE_EXTRA_STATUS_DECLINE;
                  x64_run_extra_all; x64_lo32; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  MATCH_MP_TAC X64_OUTPUT_POP_RCX_RET_EXEC THEN
  MAP_EVERY EXISTS_TAC [`target:word64`; `2`] THEN
  REWRITE_TAC[x64_stack_words; X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  MP_TAC (REWRITE_RULE[x64_stack_words] (ASSUME `x64_stack_words d target`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_OUTPUT_RETURN_ERROR = prove
 (`!bias d target Q.
     x64_output_loaded (x64_dmem d) bias /\
     x64_stack_words d target /\
     (!out.
        x64_regs out RAX = W64 3 /\
        x64_regs out RSP = w64_add (w64_add (x64_regs d RSP) (W64 8)) (W64 8) /\
        x64_dmem out = x64_dmem d ==>
        Q (MK_x64_state out target)) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1500027 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (MATCH_MP X64_OUTPUT_LOADED_SLICES
    (ASSUME `x64_output_loaded (x64_dmem d) bias`))))))) THEN
  REWRITE_TAC[x64_output_error_ret; X64_BYTES_AT_APPEND; X64_W64_OFFSET_ADD; X64_W64_SITE_OFFSET;
              x64_out_status_error; x64_out_restore_error; x64_out_return_error;
              LENGTH_MAP; LENGTH] THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_out_status_error; GSYM x64_out_restore_accept; GSYM x64_out_return_accept] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN
    `?rest. x64_current_bytes (x64_dmem d) (W64 (1500027 + bias)) 15 =
            APPEND x64_out_status_error rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_status_error; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_STATUS_ERROR_NONE; X64_DECODE_EXTRA_STATUS_ERROR;
                  x64_run_extra_all; x64_lo32; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  MATCH_MP_TAC X64_OUTPUT_POP_RCX_RET_EXEC THEN
  MAP_EVERY EXISTS_TAC [`target:word64`; `3`] THEN
  REWRITE_TAC[x64_stack_words; X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  MP_TAC (REWRITE_RULE[x64_stack_words] (ASSUME `x64_stack_words d target`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_OUTPUT_RETURN_OK_JUMP = prove
 (`!bias d target Q.
     x64_output_loaded (x64_dmem d) bias /\
     x64_stack_words d target /\
     (!out.
        x64_regs out RAX = W64 3 /\
        x64_regs out RSP = w64_add (w64_add (x64_regs d RSP) (W64 8)) (W64 8) /\
        x64_dmem out = x64_dmem d ==>
        Q (MK_x64_state out target)) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1499858 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (CONJUNCT1 (MATCH_MP X64_OUTPUT_LOADED_SLICES
    (ASSUME `x64_output_loaded (x64_dmem d) bias`))) THEN DISCH_TAC THEN
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN
    `?rest. x64_current_bytes (x64_dmem d) (W64 (1499858 + bias)) 15 =
            APPEND x64_out_jump_ok rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[X64_LEN_OUT_JUMP_OK] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_JUMP_OK; x64_interp_all; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_JUMP_OK_TARGET; X64_W64_SITE_OFFSET; W64_ADD_W64] THEN
  SUBGOAL_THEN `((1499858 + 5) + bias) + 164 = 1500027 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `((1499858 + 5) + bias) + 164 = (1499858 + 5 + 164) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    MATCH_MP_TAC X64_OUTPUT_RETURN_ERROR THEN EXISTS_TAC `target:word64` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_OUTPUT_RETURN_RESOURCE_JUMP = prove
 (`!bias d target Q.
     x64_output_loaded (x64_dmem d) bias /\
     x64_stack_words d target /\
     (!out.
        x64_regs out RAX = W64 3 /\
        x64_regs out RSP = w64_add (w64_add (x64_regs d RSP) (W64 8)) (W64 8) /\
        x64_dmem out = x64_dmem d ==>
        Q (MK_x64_state out target)) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1499891 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (MATCH_MP X64_OUTPUT_LOADED_SLICES
    (ASSUME `x64_output_loaded (x64_dmem d) bias`))))) THEN DISCH_TAC THEN
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN
    `?rest. x64_current_bytes (x64_dmem d) (W64 (1499891 + bias)) 15 =
            APPEND x64_out_jump_resource rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[X64_LEN_OUT_JUMP_RESOURCE] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_JUMP_RESOURCE; x64_interp_all; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_JUMP_RESOURCE_TARGET; X64_W64_SITE_OFFSET; W64_ADD_W64] THEN
  SUBGOAL_THEN `((1499891 + 5) + bias) + 131 = 1500027 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `((1499891 + 5) + bias) + 131 = (1499891 + 5 + 131) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    MATCH_MP_TAC X64_OUTPUT_RETURN_ERROR THEN EXISTS_TAC `target:word64` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: Accept Arm (`LEA RDI, "accept"` + `CALL puts@PLT`) & Full ELF     *)
(* ------------------------------------------------------------------------- *)
let X64_OUTPUT_ACCEPT_CALL = prove
 (`!bias d slotOld Q.
     x64_output_loaded (x64_dmem d) bias /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     Q (MK_x64_state
          (x64_call_state (x64_set_reg d RDI (W64 (10639 + bias))) (W64 (1499875 + bias)))
          (W64 (2633632 + bias))) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1499863 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (CONJUNCT1 (CONJUNCT2 (MATCH_MP X64_OUTPUT_LOADED_SLICES
    (ASSUME `x64_output_loaded (x64_dmem d) bias`)))) THEN
  REWRITE_TAC[x64_output_accept_arm; X64_BYTES_AT_APPEND; X64_W64_OFFSET_ADD; X64_W64_SITE_OFFSET;
              x64_out_format_accept; LENGTH_MAP; LENGTH] THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_out_format_accept] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  (* Step 1: LEA RDI, [RIP - 1489231] -> RDI = W64 (10639 + bias) *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN
    `?rest. x64_current_bytes (x64_dmem d) (W64 (1499863 + bias)) 15 =
            APPEND x64_out_format_accept rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_format_accept; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_FORMAT_ACCEPT_NONE; X64_DECODE_EXTRA_FORMAT_ACCEPT;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN
    `w64_add (W64 (1499870 + bias)) (W64 (WORD64_MOD - 1489231)) = W64 (10639 + bias)`
    SUBST1_TAC THENL
   [REWRITE_TAC[W64_ADD_W64; W64_EQ_IFF; U64_W64] THEN
    SUBGOAL_THEN
      `(1499870 + bias) + (WORD64_MOD - 1489231) = WORD64_MOD + (10639 + bias)`
      SUBST1_TAC THENL
     [SUBGOAL_THEN `1499870 = 1489231 + 10639` SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      SUBGOAL_THEN
        `((1489231 + 10639) + bias) + (WORD64_MOD - 1489231) =
         ((WORD64_MOD - 1489231) + 1489231) + (10639 + bias)` SUBST1_TAC THENL
       [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
        AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SUB_ADD THEN
        REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV];
      REWRITE_TAC[MOD_ADD_SELF_L]];
    ALL_TAC] THEN
  (* Step 2: CALL puts@PLT -> PC = W64 (2633632 + bias), pushes W64 (1499875 + bias) *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN
    `?rest2. x64_current_bytes (x64_dmem (x64_set_reg d RDI (W64 (10639 + bias))))
               (W64 (1499870 + bias)) 15 =
             APPEND x64_out_call_accept rest2`
    (X_CHOOSE_THEN `rest2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN
    REWRITE_TAC[X64_DMEM_SET_REG] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_call_accept; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_CALL_ACCEPT; x64_interp_all; x64_write_mem_all;
                  X64_DECODE_CALL_ACCEPT_TARGET; X64_W64_SITE_OFFSET; W64_ADD_W64;
                  LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"] THEN
  SUBGOAL_THEN `w64_sub (x64_regs d RSP) (W64 8) = x64_call_sp d` SUBST1_TAC THENL
   [REWRITE_TAC[x64_call_sp]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `1499870 + 5 = 1499875` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1499875 + bias) + 1133757 = 2633632 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1499875 + bias) + 1133757 = (1499875 + 1133757) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN
  MP_TAC (ASSUME
    `(Q:x64_state->bool)
       (MK_x64_state
          (x64_call_state (x64_set_reg d RDI (W64 (10639 + bias))) (W64 (1499875 + bias)))
          (W64 (2633632 + bias)))`) THEN
  REWRITE_TAC[x64_call_state; x64_call_sp; X64_DMEM_SET_REG; X64_REGS_SET_REG;
              distinctness "reg16"] THEN
  DISCH_THEN ACCEPT_TAC);;

(* Whole-ELF output file: guard file + 207-byte print_verdict post-guard text *)
let elf_output_file = new_definition
 `elf_output_file (f:elf_file) (text:byte8 list) (gap:byte8 list) <=>
    elf_guard_file f text gap /\
    elf_file_at f 1495731 x64_output_text`;;

(* Full End-to-End ELF64 Accept Capstone:
   `main`'s `CALL ca_start` -> checker -> 10-step `main` tail -> 5-step
   `print_verdict` guard -> 2-step accept arm (`LEA RDI, "accept"` +
   `CALL puts@PLT` at `2633632 + bias`, pushing return PC `1499875 + bias`). *)
let X64_PINNED_ELF_MAIN_ACCEPT_PLT_EXECUTION = prove
 (`!f text gap bias value old xs P Q d sp stackOld.
     elf_output_file f text gap /\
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
           (?slotOld. x64_load 8 (x64_dmem branch) (x64_call_sp branch) = SOME slotOld) /\
           Q (MK_x64_state
                (x64_call_state (x64_set_reg branch RDI (W64 (10639 + bias)))
                   (W64 (1499875 + bias)))
                (W64 (2633632 + bias))))) /\
     x64_ev (x64_sized_exec (1500476 + bias) xs) P
       (MK_x64_state
          (x64_hidden (x64_text_image (1500476 + bias) text)
             (x64_call_state d (x64_return_pc bias)))
          (x64_start_pc bias)) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (x64_call_pc bias))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[elf_output_file] (ASSUME `elf_output_file f text gap`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC
    `\s. ?branch.
       s = MK_x64_state branch (W64 (1499863 + bias)) /\
       x64_output_loaded (x64_dmem branch) bias /\
       (?slotOld. x64_load 8 (x64_dmem branch) (x64_call_sp branch) = SOME slotOld) /\
       Q (MK_x64_state
            (x64_call_state (x64_set_reg branch RDI (W64 (10639 + bias)))
               (W64 (1499875 + bias)))
            (W64 (2633632 + bias)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_OUTPUT_TERMINATES_LIFT THEN
    MATCH_MP_TAC X64_PINNED_ELF_MAIN_GUARD_NUMERIC_EXECUTION THEN
    MAP_EVERY EXISTS_TAC
      [`f:elf_file`; `text:byte8 list`; `gap:byte8 list`; `value:num->word64`;
       `old:word64->byte8 option`; `xs:(x64_dir#num) list`; `P:x64_state->bool`;
       `sp:num`; `stackOld:num`] THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `x:x64_state` THEN X_GEN_TAC `y:x64_state` THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`x:x64_state`; `y:x64_state`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `branch:x64_data` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    BETA_TAC THEN EXISTS_TAC `branch:x64_data` THEN
    REWRITE_TAC[x64_guard_dest] THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `branch:x64_data`) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `s:x64_state` THEN BETA_TAC THEN
    DISCH_THEN (X_CHOOSE_THEN `branch:x64_data`
      (CONJUNCTS_THEN2 SUBST1_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 (X_CHOOSE_THEN `slotOld:num` ASSUME_TAC) ASSUME_TAC)))) THEN
    MATCH_MP_TAC X64_OUTPUT_ACCEPT_CALL THEN
    EXISTS_TAC `slotOld:num` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_numeric_output_return_theorems =
 [ "X64_RUN_EXTRA_MONO", X64_RUN_EXTRA_MONO;
   "X64_OUTPUT_STEP_MONO", X64_OUTPUT_STEP_MONO;
   "X64_OUTPUT_STEP_LIFT", X64_OUTPUT_STEP_LIFT;
   "X64_OUTPUT_TERMINATES_LIFT", X64_OUTPUT_TERMINATES_LIFT;
   "X64_OUTPUT_TEXT_LENGTH", X64_OUTPUT_TEXT_LENGTH;
   "X64_ELF_EMBEDDED_OUTPUT_TEXT", X64_ELF_EMBEDDED_OUTPUT_TEXT;
   "X64_W64_SITE_OFFSET", X64_W64_SITE_OFFSET;
   "X64_OUTPUT_LOADED_SLICES", X64_OUTPUT_LOADED_SLICES;
   "X64_DECODE_NUM_FORMAT_ACCEPT_NONE", X64_DECODE_NUM_FORMAT_ACCEPT_NONE;
   "X64_DECODE_EXTRA_FORMAT_ACCEPT", X64_DECODE_EXTRA_FORMAT_ACCEPT;
   "X64_DECODE_CALL_ACCEPT_TARGET", X64_DECODE_CALL_ACCEPT_TARGET;
   "X64_DECODE_CALL_ACCEPT", X64_DECODE_CALL_ACCEPT;
   "X64_DECODE_NUM_CLEAR_ACCEPT_NONE", X64_DECODE_NUM_CLEAR_ACCEPT_NONE;
   "X64_DECODE_EXTRA_CLEAR_ACCEPT", X64_DECODE_EXTRA_CLEAR_ACCEPT;
   "X64_DECODE_POP_RCX", X64_DECODE_POP_RCX;
   "X64_DECODE_RET_CALLER", X64_DECODE_RET_CALLER;
   "X64_DECODE_NUM_STATUS_REJECT_NONE", X64_DECODE_NUM_STATUS_REJECT_NONE;
   "X64_DECODE_EXTRA_STATUS_REJECT", X64_DECODE_EXTRA_STATUS_REJECT;
   "X64_DECODE_NUM_STATUS_DECLINE_NONE", X64_DECODE_NUM_STATUS_DECLINE_NONE;
   "X64_DECODE_EXTRA_STATUS_DECLINE", X64_DECODE_EXTRA_STATUS_DECLINE;
   "X64_DECODE_NUM_STATUS_ERROR_NONE", X64_DECODE_NUM_STATUS_ERROR_NONE;
   "X64_DECODE_EXTRA_STATUS_ERROR", X64_DECODE_EXTRA_STATUS_ERROR;
   "X64_DECODE_JUMP_OK_TARGET", X64_DECODE_JUMP_OK_TARGET;
   "X64_DECODE_JUMP_OK", X64_DECODE_JUMP_OK;
   "X64_DECODE_JUMP_RESOURCE_TARGET", X64_DECODE_JUMP_RESOURCE_TARGET;
   "X64_DECODE_JUMP_RESOURCE", X64_DECODE_JUMP_RESOURCE;
   "X64_OUTPUT_RET_STEP", X64_OUTPUT_RET_STEP;
   "X64_OUTPUT_POP_RCX_RET_EXEC", X64_OUTPUT_POP_RCX_RET_EXEC;
   "X64_OUTPUT_RETURN_ACCEPT", X64_OUTPUT_RETURN_ACCEPT;
   "X64_OUTPUT_RETURN_REJECT", X64_OUTPUT_RETURN_REJECT;
   "X64_OUTPUT_RETURN_DECLINE", X64_OUTPUT_RETURN_DECLINE;
   "X64_OUTPUT_RETURN_ERROR", X64_OUTPUT_RETURN_ERROR;
   "X64_OUTPUT_RETURN_OK_JUMP", X64_OUTPUT_RETURN_OK_JUMP;
   "X64_OUTPUT_RETURN_RESOURCE_JUMP", X64_OUTPUT_RETURN_RESOURCE_JUMP;
   "X64_OUTPUT_ACCEPT_CALL", X64_OUTPUT_ACCEPT_CALL;
   "X64_PINNED_ELF_MAIN_ACCEPT_PLT_EXECUTION", X64_PINNED_ELF_MAIN_ACCEPT_PLT_EXECUTION ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 numeric output return theorem: " ^ name);
      Printf.printf "[X64 NUMERIC OUTPUT RETURN VERIFIED] %s\n%!" name)
    x64_numeric_output_return_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_numeric_output_return";;
