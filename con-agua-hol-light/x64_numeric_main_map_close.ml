(* ========================================================================= *)
(* x64_numeric_main_map_close.ml: Faithful HOL Light port of                 *)
(* `X64MainMapDecode.v`, `X64MainMapFlags.v`, `X64MainMapGuard.v`,           *)
(* `X64MainMapCall.v`, `X64MainMapRoute.v`, `X64MainMapReturn.v`,            *)
(* `X64MainCloseDecode.v`, and `X64MainClose.v` over genuine fixed-width     *)
(* `word64`/`byte8` and the concrete label-free x86-64 byte machine.         *)
(*                                                                           *)
(* Proves the complete concrete `fstat` return -> regular-file/size guard -> *)
(* `mmap@PLT` -> `close@PLT` -> BSS `mapped` flag -> region entry pipeline   *)
(* in `main`:                                                                *)
(*   - Part 1 (`X64MainMapDecode.v`): `x64_scalar` decoder (`AND r32,[mem]`, *)
(*     `CMP EAX,imm32`, `SETcc r8`, `AND r8,r8`, `CMP r8,imm8`,              *)
(*     REX.WRB `TEST r64,r64`, REX.RB `XOR r32,r32`) and `x64_map_step`      *)
(*     extending `x64_argv_step` only when all earlier decoders return NONE. *)
(*   - Part 2 (`X64MainMapFlags.v`): exact 32-bit/8-bit/64-bit flag algebra  *)
(*     proving `X64_MAP_FLAGS_CLASSIFIED` (`test CNE` iff `~eligible`).      *)
(*   - Part 3 (`X64MainMapGuard.v`, `X64MainMapCall.v`, `X64MainMapRoute.v`):*)
(*     61-byte `mapText` at `1498409 + bias` (ELF offset `1494313`),         *)
(*     10-step `X64_MAIN_MAP_GUARD` (`1498409` -> `1498498` fallback vs      *)
(*     `1498444` mmap), 7-step `X64_MAIN_MAP_CALL` (`1498444` -> `mmap@PLT`  *)
(*     at `2633344 + bias`), and `X64_MAIN_MAP_ROUTE` from `fstat` pre-RET.  *)
(*   - Part 4 (`X64MainMapReturn.v`, `X64MainCloseDecode.v`,                 *)
(*     `X64MainClose.v`): 16-byte `closeText` at `1498470 + bias` (ELF       *)
(*     offset `1494374`) -> `MAP_FAILED` fallback `1498498` vs `close@PLT`   *)
(*     `2633360 + bias`, `x64_close_step` (`C6 /0` RIP-relative byte store   *)
(*     + `REX.B MOV r32,imm32`), 12-byte `exitText` at `1498486 + bias`      *)
(*     (ELF offset `1494390`), and unified `X64_MAIN_CLOSE_RETURN` landing   *)
(*     both mapped (`BSS 2642648+bias := 1`) and buffered paths at           *)
(*     `1498697 + bias` (`x64_input_ready`).                                 *)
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
open X64_numeric_main_loops;;
open X64_numeric_main_argv_strtol;;
open X64_numeric_main_boot;;
open X64_numeric_main_fstat;;

let step_eval_m = X64_numeric_output_tagged.step_eval_t;;
let tail_decode_eval_m = X64_numeric_output_tagged.tail_decode_eval_t;;
let extra_eval_m = X64_numeric_output_tagged.extra_eval_t;;
let unsigned_le_conv_m = X64_numeric_output_tagged.unsigned_le_conv_t;;

(* ------------------------------------------------------------------------- *)
(* Part 1: `X64MainMapDecode.v` — Scalar Instruction Decoder & `x64_map_step`*)
(* ------------------------------------------------------------------------- *)
let x64_scalar_INDUCT, x64_scalar_RECURSION = define_type
  "x64_scalar = XAndMem32 reg16 x64_addr
              | XCmpAcc num
              | XSetByte x64_cond reg16
              | XAndByte reg16 reg16
              | XCmpByte reg16 num
              | XScalarExtra x64_extra";;

let x64_byte_reg = new_definition
 `x64_byte_reg (r:reg16) <=> r = RAX \/ r = RCX \/ r = RDX \/ r = RBX`;;

let x64_decode_scalar = new_definition
 `x64_decode_scalar (xs:byte8 list) : (x64_scalar # num) option =
    match xs with
    | [] -> NONE
    | CONS op args ->
        let b = U8 op in
        if b = 35 then
          match x64_decode_rm 0 args with
          | SOME (r, XMem a, n) -> SOME (XAndMem32 r a, 1 + n)
          | _ -> NONE
        else if b = 61 then
          match x64_unsigned_le 4 args with
          | SOME v -> SOME (XCmpAcc v, 5)
          | NONE -> NONE
        else if b = 15 then
          match args with
          | CONS second tail ->
              if 144 <= U8 second then
                match x64_decode_cond (U8 second - 144), x64_decode_rm 0 tail with
                | SOME c, SOME (RAX, XReg r, 1) ->
                    if x64_byte_reg r then SOME (XSetByte c r, 3) else NONE
                | _ -> NONE
              else NONE
          | _ -> NONE
        else if b = 32 then
          match x64_decode_rm 0 args with
          | SOME (src, XReg dst, 1) ->
              if x64_byte_reg src /\ x64_byte_reg dst then SOME (XAndByte dst src, 2) else NONE
          | _ -> NONE
        else if b = 128 then
          match args with
          | CONS b1 (CONS imm tail) ->
              (match x64_decode_rm 0 args with
               | SOME (RDI, XReg dst, 1) ->
                   if x64_byte_reg dst then SOME (XCmpByte dst (U8 imm), 3) else NONE
               | _ -> NONE)
          | _ -> NONE
        else if b = 77 then
          match args with
          | CONS second tail ->
              if U8 second = 133 then
                match x64_decode_rm 77 tail with
                | SOME (r, XReg q, 1) ->
                    if r = q then SOME (XScalarExtra (XTestSelf r), 3) else NONE
                | _ -> NONE
              else NONE
          | _ -> NONE
        else if b = 69 then
          match args with
          | CONS second tail ->
              if U8 second = 49 then
                match x64_decode_rm 69 tail with
                | SOME (r, XReg q, 1) ->
                    if r = q then SOME (XScalarExtra (XZero32 r), 3) else NONE
                | _ -> NONE
              else NONE
          | _ -> NONE
        else NONE`;;

let x64_lo_byte = new_definition
 `x64_lo_byte (d:x64_data) (r:reg16) : num = U64 (x64_regs d r) MOD 256`;;

let x64_put_low = new_definition
 `x64_put_low (d:x64_data) (r:reg16) (x:num) : x64_data =
    x64_set_reg d r (W64 (x MOD 256 + (U64 (x64_regs d r) DIV 256) * 256))`;;

let x64_flags8 = new_definition
 `x64_flags8 (v:num) (c:bool) (a:bool) (ov:bool) : x64_flags =
    MK_flags c (bit_parity_n 8 v) a (v = 0) (128 <= v MOD 256) ov`;;

let x64_cmp_flags8 = new_definition
 `x64_cmp_flags8 (x:num) (y:num) : x64_flags =
    let v = (x + (256 - y MOD 256)) MOD 256 in
    let sx = 128 <= x MOD 256 in
    let sy = 128 <= y MOD 256 in
    let sv = 128 <= v in
    x64_flags8 v (x < y) (x MOD 16 < y MOD 16) (~(sx <=> sy) /\ ~(sv <=> sx))`;;

let x64_set_cond = new_definition
 `x64_set_cond (d:x64_data) (c:x64_cond) (r:reg16) : x64_data =
    x64_put_low d r (if x64_test_cond c (x64_stat d) then 1 else 0)`;;

let x64_and_bytes = new_definition
 `x64_and_bytes (d:x64_data) (r:reg16) (q:reg16) (af:bool) : x64_data =
    let v = bit_op_n 8 (/\) (x64_lo_byte d r) (x64_lo_byte d q) in
    x64_put_low (x64_set_flags d (x64_flags8 v F af F)) r v`;;

let x64_cmp_low = new_definition
 `x64_cmp_low (d:x64_data) (r:reg16) (y:num) : x64_data =
    x64_set_flags d (x64_cmp_flags8 (x64_lo_byte d r) y)`;;

let x64_and_memory = new_definition
 `x64_and_memory (d:x64_data) (r:reg16) (x:word64) (af:bool) : x64_data =
    x64_narrow_result d r (bit_op_n 32 (/\) (x64_low_reg d r) (x64_lo32 (U64 x))) af`;;

let x64_cmp_acc = new_definition
 `x64_cmp_acc (d:x64_data) (z:num) : x64_data =
    x64_set_flags d (x64_cmp_flags32 (x64_low_reg d RAX) z)`;;

let x64_run_scalar_all = new_recursive_definition x64_scalar_RECURSION
 `(x64_run_scalar_all d n (XAndMem32 r a) (P:x64_state->bool) <=>
     x64_read_mem_all 4 d (x64_eval_addr d a)
       (\x t. !af. P (MK_x64_state (x64_and_memory t r x af) n))) /\
  (x64_run_scalar_all d n (XCmpAcc z) P <=>
     P (MK_x64_state (x64_cmp_acc d z) n)) /\
  (x64_run_scalar_all d n (XSetByte c r) P <=>
     P (MK_x64_state (x64_set_cond d c r) n)) /\
  (x64_run_scalar_all d n (XAndByte r q) P <=>
     !af. P (MK_x64_state (x64_and_bytes d r q af) n)) /\
  (x64_run_scalar_all d n (XCmpByte r y) P <=>
     P (MK_x64_state (x64_cmp_low d r y) n)) /\
  (x64_run_scalar_all d n (XScalarExtra old) P <=>
     x64_run_extra_all d n old P)`;;

let x64_map_fresh = new_definition
 `x64_map_fresh (p:word64) (xs:byte8 list) <=>
    x64_numeric_decode p xs = NONE /\
    x64_decode_extra xs = NONE /\
    x64_decode_dec64 xs = NONE /\
    x64_decode_test32 xs = NONE /\
    x64_decode_dec32 xs = NONE`;;

let x64_map_step = new_definition
 `x64_map_step (P:x64_state->bool) (s:x64_state) <=>
    x64_argv_step P s \/
    (let p = x64_pc s in
     let d = x64_machine s in
     let xs = x64_current_bytes (x64_dmem d) p 15 in
     x64_map_fresh p xs /\
     match x64_decode_scalar xs with
     | NONE -> F
     | SOME (op, len) -> x64_run_scalar_all d (w64_offset p len) op P)`;;

let X64_RUN_SCALAR_ALL_MONO = prove
 (`!op d n P Q. (!s. P s ==> Q s) ==> x64_run_scalar_all d n op P ==> x64_run_scalar_all d n op Q`,
  MATCH_MP_TAC x64_scalar_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_run_scalar_all] THEN DISCH_TAC THENL
   [REWRITE_TAC[x64_read_mem_all] THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `v:num` SUBST1_TAC)
      (ISPEC `x64_load 4 (x64_dmem d) (x64_eval_addr d a1)` X64_OPTION_CASES) THEN
    REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    DISCH_TAC THEN X_GEN_TAC `af:bool` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM MATCH_ACCEPT_TAC;
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    DISCH_TAC THEN X_GEN_TAC `af:bool` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM MATCH_ACCEPT_TAC;
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    DISCH_TAC THEN MATCH_MP_TAC X64_RUN_EXTRA_MONO THEN
    EXISTS_TAC `P:x64_state->bool` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_MAP_STEP_MONO = prove
 (`!P Q. (!t. P t ==> Q t) ==> (!s. x64_map_step P s ==> x64_map_step Q s)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun hpq ->
    X_GEN_TAC `s:x64_state` THEN
    REWRITE_TAC[x64_map_step; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    DISCH_THEN (DISJ_CASES_THEN2
      (fun h -> DISJ1_TAC THEN
                ACCEPT_TAC (MP (SPEC `s:x64_state` (MP (SPECL [`P:x64_state->bool`; `Q:x64_state->bool`] X64_ARGV_STEP_MONO) hpq)) h))
      (fun h -> DISJ2_TAC THEN CONJ_TAC THENL
                 [ACCEPT_TAC (CONJUNCT1 h);
                  MP_TAC (CONJUNCT2 h) THEN
                  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `pr:x64_scalar#num` SUBST1_TAC)
                    (ISPEC `x64_decode_scalar (x64_current_bytes (x64_dmem (x64_machine s)) (x64_pc s) 15)`
                      X64_OPTION_CASES) THENL
                   [REWRITE_TAC[];
                    STRUCT_CASES_TAC (ISPEC `pr:x64_scalar#num` PAIR_SURJECTIVE) THEN
                    REWRITE_TAC[] THEN MATCH_MP_TAC X64_RUN_SCALAR_ALL_MONO THEN
                    ACCEPT_TAC hpq]]))));;

let X64_MAP_STEP_LIFT_ARGV = prove
 (`!P s. x64_argv_step P s ==> x64_map_step P s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_map_step] THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_MAP_STEP_LIFT_OUTPUT = prove
 (`!P s. x64_output_step P s ==> x64_map_step P s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_MAP_STEP_LIFT_ARGV THEN
  MATCH_MP_TAC X64_ARGV_STEP_LIFT_OUTPUT THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_MAP_TERMINATES_LIFT_ARGV = prove
 (`!Q s. x64_terminates x64_argv_step Q s ==> x64_terminates x64_map_step Q s`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun hterm ->
    REWRITE_TAC[x64_terminates] THEN X_GEN_TAC `R:x64_state->bool` THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MP_TAC hterm THEN REWRITE_TAC[x64_terminates] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `u:x64_state` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC X64_MAP_STEP_LIFT_ARGV THEN
      FIRST_ASSUM ACCEPT_TAC]));;

let X64_MAP_SCALAR_STEP = prove
 (`!bias a k d xs op n Q.
     LENGTH xs <= 15 /\
     a + n = k /\
     (!tail. x64_map_fresh (W64 (a + bias)) (APPEND xs tail)) /\
     (!tail. x64_decode_scalar (APPEND xs tail) = SOME (op, n)) /\
     x64_bytes_at (x64_dmem d) (W64 (a + bias)) xs /\
     x64_run_scalar_all d (W64 (k + bias)) op (x64_terminates x64_map_step Q) ==>
     x64_terminates x64_map_step Q (MK_x64_state d (W64 (a + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_MAP_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN `?tail. x64_current_bytes (x64_dmem d) (W64 (a + bias)) 15 = APPEND xs tail`
    (X_CHOOSE_THEN `tail:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[x64_map_step; x64_pc; x64_machine; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN DISJ2_TAC THEN
  ASM_REWRITE_TAC[X64_W64_SITE_OFFSET]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: `X64MainMapFlags.v` — Exact Flag Algebra for Mode & Size Check    *)
(* ------------------------------------------------------------------------- *)
let x64_regular_mode = new_definition
 `x64_regular_mode (mode:num) <=> bit_op_n 32 (/\) 61440 mode = 32768`;;

let x64_pos_signed64 = new_definition
 `x64_pos_signed64 (w:word64) <=> 0 < U64 w /\ U64 w < WORD64_HALF`;;

let x64_eligible = new_definition
 `x64_eligible (mode:num) (size:word64) <=> x64_regular_mode mode /\ x64_pos_signed64 size`;;

let x64_mask_ready = new_definition
 `x64_mask_ready (d:x64_data) : x64_data = x64_set_reg d RAX (W64 61440)`;;

let x64_mode_masked = new_definition
 `x64_mode_masked (d:x64_data) (mode:num) (af:bool) : x64_data =
    x64_and_memory (x64_mask_ready d) RAX (W64 mode) af`;;

let x64_mode_checked = new_definition
 `x64_mode_checked (d:x64_data) (mode:num) (af:bool) : x64_data =
    x64_cmp_acc (x64_mode_masked d mode af) 32768`;;

let x64_mode_result = new_definition
 `x64_mode_result (d:x64_data) (mode:num) (af:bool) : x64_data =
    x64_set_cond (x64_mode_checked d mode af) CE RAX`;;

let x64_size_flags = new_definition
 `x64_size_flags (d:x64_data) (af:bool) : x64_data =
    x64_set_flags d (x64_flags_from_result (x64_regs d R14) F af F)`;;

let x64_size_result = new_definition
 `x64_size_result (d:x64_data) (af:bool) : x64_data =
    x64_set_cond (x64_size_flags d af) CG RCX`;;

let x64_combined = new_definition
 `x64_combined (d:x64_data) (af:bool) : x64_data = x64_and_bytes d RCX RAX af`;;

let x64_decision = new_definition
 `x64_decision (d:x64_data) (af:bool) : x64_data = x64_cmp_low (x64_combined d af) RCX 1`;;

let x64_marked = new_definition
 `x64_marked (d:x64_data) (mode:num) (size:word64) (af1:bool) (af2:bool) : x64_data =
    x64_size_result (x64_set_reg (x64_mode_result d mode af1) R14 size) af2`;;

let X64_BIT_OP_AND_LE_L = prove
 (`!n a b. bit_op_n n (/\) a b <= a`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[bit_op_n; LE_0] THEN
  SUBGOAL_THEN `a = (if ODD a then 1 else 0) + 2 * (a DIV 2)`
    (fun h -> GEN_REWRITE_TAC RAND_CONV [h]) THENL
   [MP_TAC (SPECL [`a:num`; `2`] DIVISION) THEN
    SUBGOAL_THEN `~(2 = 0)` (fun h2 -> REWRITE_TAC[h2]) THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (fun hdiv -> GEN_REWRITE_TAC LAND_CONV [hdiv]) ASSUME_TAC) THEN
    SUBGOAL_THEN `a MOD 2 = if ODD a then 1 else 0` SUBST1_TAC THENL
     [REWRITE_TAC[ODD_MOD; COND_RAND] THEN
      DISJ_CASES_TAC (SPECL [`a MOD 2`; `1`] LTE_CASES) THENL
       [SUBGOAL_THEN `a MOD 2 = 0` SUBST1_TAC THENL
         [MP_TAC (ASSUME `a MOD 2 < 1`) THEN REWRITE_TAC[LT; ONE];
          CONV_TAC NUM_REDUCE_CONV];
        SUBGOAL_THEN `a MOD 2 = 1` SUBST1_TAC THENL
         [REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
           [REWRITE_TAC[GSYM LT_SUC_LE] THEN
            SUBGOAL_THEN `SUC 1 = 2` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC];
            FIRST_ASSUM ACCEPT_TAC];
          CONV_TAC NUM_REDUCE_CONV]];
      GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC MULT_SYM];
    ALL_TAC] THEN
  MATCH_MP_TAC LE_ADD2 THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[LE_REFL; LE_0];
    REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC]);;

let X64_PUT_LOW_LO_BYTE = prove
 (`!d r x. x64_lo_byte (x64_put_low d r x) r = x MOD 256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_lo_byte; x64_put_low; X64_REGS_SET_REG; U64_W64] THEN
  SUBGOAL_THEN `x MOD 256 + (U64 (x64_regs d r) DIV 256) * 256 < WORD64_MOD` ASSUME_TAC THENL
   [MP_TAC (SPEC `x64_regs d r` U64_LT) THEN DISCH_TAC THEN
    MP_TAC (SPECL [`U64 (x64_regs d r)`; `256`] DIVISION) THEN
    SUBGOAL_THEN `~(256 = 0)` (fun h -> REWRITE_TAC[h]) THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN `x MOD 256 < 256` ASSUME_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `U64 (x64_regs d r) DIV 256 < WORD64_MOD DIV 256` ASSUME_TAC THENL
     [SUBGOAL_THEN `U64 (x64_regs d r) DIV 256 * 256 < (WORD64_MOD DIV 256) * 256` MP_TAC THENL
       [SUBGOAL_THEN `(WORD64_MOD DIV 256) * 256 = WORD64_MOD` SUBST1_TAC THENL
         [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
        MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `U64 (x64_regs d r)` THEN CONJ_TAC THENL
         [GEN_REWRITE_TAC RAND_CONV [ASSUME `U64 (x64_regs d r) = U64 (x64_regs d r) DIV 256 * 256 + U64 (x64_regs d r) MOD 256`] THEN
          REWRITE_TAC[LE_ADD];
          FIRST_ASSUM ACCEPT_TAC];
        REWRITE_TAC[LT_MULT_RCANCEL] THEN DISCH_THEN (ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC] THEN
    SUBGOAL_THEN `SUC (U64 (x64_regs d r) DIV 256) <= WORD64_MOD DIV 256` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM LT_SUC_LE; LT_SUC]; ALL_TAC] THEN
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `256 + (U64 (x64_regs d r) DIV 256) * 256` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[LT_ADD_RCANCEL];
      SUBGOAL_THEN `256 + (U64 (x64_regs d r) DIV 256) * 256 = SUC (U64 (x64_regs d r) DIV 256) * 256`
        SUBST1_TAC THENL
       [REWRITE_TAC[MULT_CLAUSES] THEN MATCH_ACCEPT_TAC ADD_SYM; ALL_TAC] THEN
      SUBGOAL_THEN `WORD64_MOD = (WORD64_MOD DIV 256) * 256` SUBST1_TAC THENL
       [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[LE_MULT_RCANCEL]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV) [MULT_SYM] THEN
  REWRITE_TAC[MOD_MULT_ADD; MOD_MOD_REFL]);;

let X64_SET_COND_LO_BYTE = prove
 (`!d c r. x64_lo_byte (x64_set_cond d c r) r = if x64_test_cond c (x64_stat d) then 1 else 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_set_cond; X64_PUT_LOW_LO_BYTE] THEN
  COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_MODE_FLAG = prove
 (`!d mode af.
     mode < 4294967296 ==>
     x64_lo_byte (x64_mode_result d mode af) RAX = if x64_regular_mode mode then 1 else 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_mode_result; X64_SET_COND_LO_BYTE] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[x64_mode_checked; x64_cmp_acc; x64_mode_masked; x64_and_memory; x64_mask_ready;
              x64_narrow_result; x64_set_flags; x64_stat; x64_test_cond; x64_cmp_flags32;
              x64_flags32; fl_zf; x64_low_reg; x64_lo32; X64_REGS_SET_REG; X64_REGS_SET_FLAGS;
              U64_W64; LET_DEF; LET_END_DEF; x64_regular_mode] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `61440 MOD WORD64_MOD MOD 4294967296 = 61440` SUBST1_TAC THENL
   [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `mode < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `4294967296` THEN
    ASM_REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  SUBGOAL_THEN `bit_op_n 32 (/\) 61440 mode <= 61440` ASSUME_TAC THENL
   [MATCH_ACCEPT_TAC X64_BIT_OP_AND_LE_L; ALL_TAC] THEN
  SUBGOAL_THEN `bit_op_n 32 (/\) 61440 mode < 4294967296` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `61440` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `bit_op_n 32 (/\) 61440 mode < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `4294967296` THEN
    ASM_REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  SUBGOAL_THEN `32768 MOD 4294967296 = 32768` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `4294967296 - 32768 = 4294934528` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ABBREV_TAC `m = bit_op_n 32 (/\) 61440 mode` THEN
  DISJ_CASES_TAC (SPECL [`m:num`; `32768`] LTE_CASES) THENL
   [SUBGOAL_THEN `m + 4294934528 < 4294967296` ASSUME_TAC THENL
     [SUBGOAL_THEN `4294967296 = 32768 + 4294934528` SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[LT_ADD_RCANCEL]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN
    SUBGOAL_THEN `(m + 4294934528 = 0) <=> F` SUBST1_TAC THENL
     [REWRITE_TAC[ADD_EQ_0] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `(m = 32768) <=> F` SUBST1_TAC THENL
     [REWRITE_TAC[] THEN DISCH_THEN (fun eq ->
        MP_TAC (ASSUME `m < 32768`) THEN REWRITE_TAC[eq] THEN CONV_TAC NUM_REDUCE_CONV);
      REWRITE_TAC[]];
    SUBGOAL_THEN `m + 4294934528 = 4294967296 + (m - 32768)` SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [GSYM (SPECL [`m + 4294934528`; `4294967296 + (m - 32768)`; `32768`] EQ_ADD_RCANCEL)] THEN
      REWRITE_TAC[GSYM ADD_ASSOC] THEN
      SUBGOAL_THEN `(m - 32768) + 32768 = m` SUBST1_TAC THENL
       [MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `4294934528 + 32768 = 4294967296` SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; MATCH_ACCEPT_TAC ADD_SYM];
      ALL_TAC] THEN
    REWRITE_TAC[MOD_ADD_SELF_L] THEN
    SUBGOAL_THEN `m - 32768 < 4294967296` ASSUME_TAC THENL
     [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM (MATCH_MP SUB_ADD (ASSUME `32768 <= m`))] THEN
      REWRITE_TAC[LE_ADD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN EQ_TAC THEN DISCH_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM (MATCH_MP SUB_ADD (ASSUME `32768 <= m`))] THEN
      ASM_REWRITE_TAC[ADD_CLAUSES];
      ASM_REWRITE_TAC[SUB_REFL]]]);;

let X64_POSITIVE_TEST = prove
 (`!v af. x64_test_cond CG (x64_flags_from_result v F af F) <=> x64_pos_signed64 v`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_test_cond; x64_flags_from_result; fl_zf; fl_sf; fl_ofl;
              w64_msb; x64_pos_signed64; NOT_LE; GSYM LT_NZ]);;

let X64_SIZE_FLAG = prove
 (`!d af.
     x64_lo_byte (x64_size_result d af) RCX = if x64_pos_signed64 (x64_regs d R14) then 1 else 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_size_result; X64_SET_COND_LO_BYTE; x64_size_flags;
              x64_stat; x64_set_flags; X64_POSITIVE_TEST]);;

let X64_COMBINED_FLAG = prove
 (`!d af a c.
     x64_lo_byte d RAX = (if a then 1 else 0) /\
     x64_lo_byte d RCX = (if c then 1 else 0) ==>
     (x64_test_cond CNE (x64_stat (x64_decision d af)) <=> ~(a /\ c))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[x64_decision; x64_cmp_low; x64_combined; x64_and_bytes; x64_stat; x64_set_flags;
              x64_test_cond; x64_cmp_flags8; x64_flags8; fl_zf; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[X64_PUT_LOW_LO_BYTE] THEN
  ASM_REWRITE_TAC[] THEN
  BOOL_CASES_TAC `a:bool` THEN BOOL_CASES_TAC `c:bool` THEN
  REWRITE_TAC[num_CONV `8`; num_CONV `7`; num_CONV `6`; num_CONV `5`;
              num_CONV `4`; num_CONV `3`; num_CONV `2`; ONE; bit_op_n] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_MAP_FLAGS_CLASSIFIED = prove
 (`!d mode size af1 af2 af3.
     mode < 4294967296 ==>
     (x64_test_cond CNE (x64_stat (x64_decision (x64_marked d mode size af1 af2) af3)) <=>
      ~x64_eligible mode size)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_eligible] THEN
  MATCH_MP_TAC X64_COMBINED_FLAG THEN CONJ_TAC THENL
   [REWRITE_TAC[x64_marked; x64_size_result; x64_set_cond; x64_put_low; x64_size_flags;
                x64_lo_byte; X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
    REWRITE_TAC[GSYM x64_lo_byte] THEN MATCH_MP_TAC X64_MODE_FLAG THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_marked; X64_SIZE_FLAG; X64_REGS_SET_REG]]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: `X64MainMapGuard.v`, `X64MainMapCall.v`, `X64MainMapRoute.v`      *)
(* ------------------------------------------------------------------------- *)
let x64_file_mask     = new_definition `x64_file_mask     : byte8 list = MAP B8 [184; 0; 240; 0; 0]`;;
let x64_load_mode     = new_definition `x64_load_mode     : byte8 list = MAP B8 [35; 68; 36; 64]`;;
let x64_cmp_file      = new_definition `x64_cmp_file      : byte8 list = MAP B8 [61; 0; 128; 0; 0]`;;
let x64_save_regular  = new_definition `x64_save_regular  : byte8 list = MAP B8 [15; 148; 192]`;;
let x64_load_size     = new_definition `x64_load_size     : byte8 list = MAP B8 [76; 139; 116; 36; 88]`;;
let x64_test_size     = new_definition `x64_test_size     : byte8 list = MAP B8 [77; 133; 246]`;;
let x64_save_positive = new_definition `x64_save_positive : byte8 list = MAP B8 [15; 159; 193]`;;
let x64_combine_bits  = new_definition `x64_combine_bits  : byte8 list = MAP B8 [32; 193]`;;
let x64_require_one   = new_definition `x64_require_one   : byte8 list = MAP B8 [128; 249; 1]`;;
let x64_to_fallback   = new_definition `x64_to_fallback   : byte8 list = MAP B8 [117; 54]`;;
let x64_no_address    = new_definition `x64_no_address    : byte8 list = MAP B8 [49; 255]`;;
let x64_length_arg    = new_definition `x64_length_arg    : byte8 list = MAP B8 [76; 137; 246]`;;
let x64_prot_read     = new_definition `x64_prot_read     : byte8 list = MAP B8 [186; 1; 0; 0; 0]`;;
let x64_map_private   = new_definition `x64_map_private   : byte8 list = MAP B8 [185; 2; 0; 0; 0]`;;
let x64_map_fd        = new_definition `x64_map_fd        : byte8 list = MAP B8 [65; 137; 232]`;;
let x64_no_offset     = new_definition `x64_no_offset     : byte8 list = MAP B8 [69; 49; 201]`;;
let x64_map_call_code = new_definition `x64_map_call_code : byte8 list = MAP B8 [232; 26; 81; 17; 0]`;;

let x64_map_text = new_definition
 `x64_map_text : byte8 list =
    APPEND x64_file_mask
      (APPEND x64_load_mode
        (APPEND x64_cmp_file
          (APPEND x64_save_regular
            (APPEND x64_load_size
              (APPEND x64_test_size
                (APPEND x64_save_positive
                  (APPEND x64_combine_bits
                    (APPEND x64_require_one
                      (APPEND x64_to_fallback
                        (APPEND x64_no_address
                          (APPEND x64_length_arg
                            (APPEND x64_prot_read
                              (APPEND x64_map_private
                                (APPEND x64_map_fd
                                  (APPEND x64_no_offset x64_map_call_code)))))))))))))))`;;

let x64_map_at = new_definition
 `x64_map_at (m:word64->byte8 option) (bias:num) <=>
    x64_bytes_at m (W64 (1498409 + bias)) x64_map_text`;;

let x64_guard_data = new_definition
 `x64_guard_data (d:x64_data) (mode:num) (size:word64) (af1:bool) (af2:bool) (af3:bool) : x64_data =
    x64_decision (x64_marked d mode size af1 af2) af3`;;

let x64_fd_arg = new_definition
 `x64_fd_arg (d:x64_data) : x64_data = x64_set_reg d R8 (W64 (x64_low_reg d RBP))`;;

let x64_first_four = new_definition
 `x64_first_four (d:x64_data) (af1:bool) : x64_data =
    let a = x64_narrow_result d RDI 0 af1 in
    let n = x64_set_reg a RSI (x64_regs a R14) in
    x64_set_reg (x64_set_reg n RDX (W64 1)) RCX (W64 2)`;;

let x64_map_args = new_definition
 `x64_map_args (d:x64_data) (af1:bool) (af2:bool) : x64_data =
    x64_narrow_result (x64_fd_arg (x64_first_four d af1)) R9 0 af2`;;

let x64_map_call_state = new_definition
 `x64_map_call_state (bias:num) (d:x64_data) (af1:bool) (af2:bool) : x64_data =
    x64_call_state (x64_map_args d af1 af2) (W64 (1498470 + bias))`;;

let x64_map_request = new_definition
 `x64_map_request (bias:num) (sp:num) (jobs:word64) (path:word64) (desc:word64) (size:word64) (out:x64_data) <=>
    x64_regs out RDI = W64 0 /\
    x64_regs out RSI = size /\
    x64_regs out RDX = W64 1 /\
    x64_regs out RCX = W64 2 /\
    x64_regs out R8 = W64 (x64_lo32 (U64 desc)) /\
    x64_regs out R9 = W64 0 /\
    x64_regs out RBP = desc /\
    x64_regs out R12 = path /\
    x64_regs out R14 = size /\
    x64_regs out RSP = W64 sp /\
    x64_load 8 (x64_dmem out) (x64_regs out RSP) = SOME (U64 (W64 (1498470 + bias))) /\
    x64_load 8 (x64_dmem out) (W64 (sp + 40)) = SOME (U64 jobs)`;;

let x64_stat_fields = new_definition
 `x64_stat_fields (sp:num) (m:word64->byte8 option) (mode:num) (size:word64) <=>
    x64_load 4 m (W64 (sp + 72)) = SOME mode /\
    x64_load 8 m (W64 (sp + 96)) = SOME (U64 size)`;;

let x64_fallback_state = new_definition
 `x64_fallback_state (sp:num) (jobs:word64) (path:word64) (desc:word64) (m:word64->byte8 option) (d:x64_data) <=>
    x64_regs d RBP = desc /\
    x64_regs d R12 = path /\
    x64_regs d RSP = W64 (sp + 8) /\
    x64_load 8 (x64_dmem d) (W64 (sp + 40)) = SOME (U64 jobs) /\
    x64_dmem d = m /\
    (?v. x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME v)`;;

let X64_LEN_MAP_TEXT = prove
 (`LENGTH x64_map_text = 61`,
  REWRITE_TAC[x64_map_text; x64_file_mask; x64_load_mode; x64_cmp_file; x64_save_regular;
              x64_load_size; x64_test_size; x64_save_positive; x64_combine_bits; x64_require_one;
              x64_to_fallback; x64_no_address; x64_length_arg; x64_prot_read; x64_map_private;
              x64_map_fd; x64_no_offset; x64_map_call_code; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_MAP_TEXT = prove
 (`!f bias value old.
     elf_file_at f 1494313 x64_map_text /\
     2642696 + bias < WORD64_MOD ==>
     x64_map_at (elf_install_image f bias elf_checker_relocations value old) bias`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_map_at] THEN
  SUBGOAL_THEN `W64 (1498409 + bias) = W64 ((1494313 + 4096) + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[X64_LEN_MAP_TEXT] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_MAP_SLICES = prove
 (`!m bias.
     x64_map_at m bias ==>
     x64_bytes_at m (W64 (1498409 + bias)) x64_file_mask /\
     x64_bytes_at m (W64 (1498414 + bias)) x64_load_mode /\
     x64_bytes_at m (W64 (1498418 + bias)) x64_cmp_file /\
     x64_bytes_at m (W64 (1498423 + bias)) x64_save_regular /\
     x64_bytes_at m (W64 (1498426 + bias)) x64_load_size /\
     x64_bytes_at m (W64 (1498431 + bias)) x64_test_size /\
     x64_bytes_at m (W64 (1498434 + bias)) x64_save_positive /\
     x64_bytes_at m (W64 (1498437 + bias)) x64_combine_bits /\
     x64_bytes_at m (W64 (1498439 + bias)) x64_require_one /\
     x64_bytes_at m (W64 (1498442 + bias)) x64_to_fallback /\
     x64_bytes_at m (W64 (1498444 + bias)) x64_no_address /\
     x64_bytes_at m (W64 (1498446 + bias)) x64_length_arg /\
     x64_bytes_at m (W64 (1498449 + bias)) x64_prot_read /\
     x64_bytes_at m (W64 (1498454 + bias)) x64_map_private /\
     x64_bytes_at m (W64 (1498459 + bias)) x64_map_fd /\
     x64_bytes_at m (W64 (1498462 + bias)) x64_no_offset /\
     x64_bytes_at m (W64 (1498465 + bias)) x64_map_call_code`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_map_at; x64_map_text; X64_BYTES_AT_APPEND; X64_W64_SITE_OFFSET] THEN
  REWRITE_TAC[x64_file_mask; x64_load_mode; x64_cmp_file; x64_save_regular;
              x64_load_size; x64_test_size; x64_save_positive; x64_combine_bits; x64_require_one;
              x64_to_fallback; x64_no_address; x64_length_arg; x64_prot_read; x64_map_private;
              x64_map_fd; x64_no_offset; LENGTH_MAP; LENGTH] THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_file_mask; GSYM x64_load_mode; GSYM x64_cmp_file; GSYM x64_save_regular;
              GSYM x64_load_size; GSYM x64_test_size; GSYM x64_save_positive; GSYM x64_combine_bits;
              GSYM x64_require_one; GSYM x64_to_fallback; GSYM x64_no_address; GSYM x64_length_arg;
              GSYM x64_prot_read; GSYM x64_map_private; GSYM x64_map_fd; GSYM x64_no_offset] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* Fast scalar & freshness evaluation helpers *)
let scalar_fresh_tac =
  REWRITE_TAC[x64_map_fresh] THEN REPEAT CONJ_TAC THENL
   [tail_decode_eval_m;
    extra_eval_m;
    REWRITE_TAC[x64_decode_dec64; MAP; APPEND; U8_B8; BYTE8_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    REWRITE_TAC[x64_decode_test32; MAP; APPEND; U8_B8; BYTE8_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    REWRITE_TAC[x64_decode_dec32; MAP; APPEND; U8_B8; BYTE8_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]];;

let scalar_decode_tac =
  REWRITE_TAC[x64_decode_scalar; MAP; APPEND; U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[x64_decode_rm; x64_decode_sib; x64_decode_base; x64_decode_disp;
              x64_decode_cond; x64_reg_of; x64_rex_field; x64_middle_field; x64_sib_scale;
              x64_byte_reg; U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_m) THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_m) THEN
  REWRITE_TAC[distinctness "reg16"] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[distinctness "reg16"];;

(* Concrete decoders for `x64_map_text` *)
let X64_DECODE_NUM_FILE_MASK_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_file_mask tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_file_mask] THEN tail_decode_eval_m);;

let X64_DECODE_EXTRA_FILE_MASK = prove
 (`!tail. x64_decode_extra (APPEND x64_file_mask tail) = SOME (XImm32 RAX 61440, 5)`,
  GEN_TAC THEN REWRITE_TAC[x64_file_mask] THEN extra_eval_m);;

let X64_FRESH_LOAD_MODE = prove
 (`!p tail. x64_map_fresh p (APPEND x64_load_mode tail)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_load_mode] THEN scalar_fresh_tac);;

let X64_DECODE_SCALAR_LOAD_MODE = prove
 (`!tail. x64_decode_scalar (APPEND x64_load_mode tail) =
          SOME (XAndMem32 RAX (MK_addr RSP NONE (W64 64)), 4)`,
  GEN_TAC THEN REWRITE_TAC[x64_load_mode] THEN scalar_decode_tac);;

let X64_FRESH_CMP_FILE = prove
 (`!p tail. x64_map_fresh p (APPEND x64_cmp_file tail)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_cmp_file] THEN scalar_fresh_tac);;

let X64_DECODE_SCALAR_CMP_FILE = prove
 (`!tail. x64_decode_scalar (APPEND x64_cmp_file tail) = SOME (XCmpAcc 32768, 5)`,
  GEN_TAC THEN REWRITE_TAC[x64_cmp_file] THEN scalar_decode_tac);;

let X64_FRESH_SAVE_REGULAR = prove
 (`!p tail. x64_map_fresh p (APPEND x64_save_regular tail)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_save_regular] THEN scalar_fresh_tac);;

let X64_DECODE_SCALAR_SAVE_REGULAR = prove
 (`!tail. x64_decode_scalar (APPEND x64_save_regular tail) = SOME (XSetByte CE RAX, 3)`,
  GEN_TAC THEN REWRITE_TAC[x64_save_regular] THEN scalar_decode_tac);;

let X64_DECODE_LOAD_SIZE = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_load_size tail) =
     SOME (XMov64 (XReg R14) (XRM (XMem (MK_addr RSP NONE (W64 88)))), 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_load_size] THEN tail_decode_eval_m);;

let X64_FRESH_TEST_SIZE = prove
 (`!p tail. x64_map_fresh p (APPEND x64_test_size tail)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_test_size] THEN scalar_fresh_tac);;

let X64_DECODE_SCALAR_TEST_SIZE = prove
 (`!tail. x64_decode_scalar (APPEND x64_test_size tail) = SOME (XScalarExtra (XTestSelf R14), 3)`,
  GEN_TAC THEN REWRITE_TAC[x64_test_size] THEN scalar_decode_tac);;

let X64_FRESH_SAVE_POSITIVE = prove
 (`!p tail. x64_map_fresh p (APPEND x64_save_positive tail)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_save_positive] THEN scalar_fresh_tac);;

let X64_DECODE_SCALAR_SAVE_POSITIVE = prove
 (`!tail. x64_decode_scalar (APPEND x64_save_positive tail) = SOME (XSetByte CG RCX, 3)`,
  GEN_TAC THEN REWRITE_TAC[x64_save_positive] THEN scalar_decode_tac);;

let X64_FRESH_COMBINE_BITS = prove
 (`!p tail. x64_map_fresh p (APPEND x64_combine_bits tail)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_combine_bits] THEN scalar_fresh_tac);;

let X64_DECODE_SCALAR_COMBINE_BITS = prove
 (`!tail. x64_decode_scalar (APPEND x64_combine_bits tail) = SOME (XAndByte RCX RAX, 2)`,
  GEN_TAC THEN REWRITE_TAC[x64_combine_bits] THEN scalar_decode_tac);;

let X64_FRESH_REQUIRE_ONE = prove
 (`!p tail. x64_map_fresh p (APPEND x64_require_one tail)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_require_one] THEN scalar_fresh_tac);;

let X64_DECODE_SCALAR_REQUIRE_ONE = prove
 (`!tail. x64_decode_scalar (APPEND x64_require_one tail) = SOME (XCmpByte RCX 1, 3)`,
  GEN_TAC THEN REWRITE_TAC[x64_require_one] THEN scalar_decode_tac);;

let X64_TO_FALLBACK_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_to_fallback tail) =
     w64_add (w64_offset p 2) (W64 54)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_to_fallback; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_m) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_TO_FALLBACK = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_to_fallback tail) = SOME (XJumpIf CNE [], 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_to_fallback; MAP; APPEND] THEN
  step_eval_m [x64_decode_at] THEN
  step_eval_m [x64_relative_cond; x64_decode_cond; x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_m) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 117) (CONS (B8 54) tail)) = w64_add (w64_offset p 2) (W64 54)`
    SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_to_fallback; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_TO_FALLBACK_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_NUM_NO_ADDRESS_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_no_address tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_no_address] THEN tail_decode_eval_m);;

let X64_DECODE_EXTRA_NO_ADDRESS = prove
 (`!tail. x64_decode_extra (APPEND x64_no_address tail) = SOME (XZero32 RDI, 2)`,
  GEN_TAC THEN REWRITE_TAC[x64_no_address] THEN extra_eval_m);;

let X64_DECODE_LENGTH_ARG = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_length_arg tail) = SOME (XMov64 (XReg RSI) (XRM (XReg R14)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_length_arg] THEN tail_decode_eval_m);;

let X64_DECODE_NUM_PROT_READ_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_prot_read tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_prot_read] THEN tail_decode_eval_m);;

let X64_DECODE_EXTRA_PROT_READ = prove
 (`!tail. x64_decode_extra (APPEND x64_prot_read tail) = SOME (XImm32 RDX 1, 5)`,
  GEN_TAC THEN REWRITE_TAC[x64_prot_read] THEN extra_eval_m);;

let X64_DECODE_NUM_MAP_PRIVATE_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_map_private tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_map_private] THEN tail_decode_eval_m);;

let X64_DECODE_EXTRA_MAP_PRIVATE = prove
 (`!tail. x64_decode_extra (APPEND x64_map_private tail) = SOME (XImm32 RCX 2, 5)`,
  GEN_TAC THEN REWRITE_TAC[x64_map_private] THEN extra_eval_m);;

let X64_DECODE_MAP_FD = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_map_fd tail) = SOME (XMov32 (XReg R8) (XReg RBP), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_map_fd] THEN tail_decode_eval_m);;

let X64_FRESH_NO_OFFSET = prove
 (`!p tail. x64_map_fresh p (APPEND x64_no_offset tail)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_no_offset] THEN scalar_fresh_tac);;

let X64_DECODE_SCALAR_NO_OFFSET = prove
 (`!tail. x64_decode_scalar (APPEND x64_no_offset tail) = SOME (XScalarExtra (XZero32 R9), 3)`,
  GEN_TAC THEN REWRITE_TAC[x64_no_offset] THEN scalar_decode_tac);;

let X64_MAP_CALL_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_map_call_code tail) =
     w64_add (w64_offset p 5) (W64 1134874)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_map_call_code; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_m) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_MAP_CALL = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_map_call_code tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_map_call_code; MAP; APPEND] THEN
  step_eval_m [x64_decode_at] THEN
  step_eval_m [x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_m) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 232) (CONS (B8 26) (CONS (B8 81) (CONS (B8 17) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 1134874)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_map_call_code; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_MAP_CALL_TARGET));
    REWRITE_TAC[]]);;

(* Helper: 4-byte `x64_load` value is strictly less than 2^32 *)
let X64_LOAD4_LT = prove
 (`!m a v. x64_load 4 m a = SOME v ==> v < 4294967296`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `4294967296 = 256 EXP 4` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SPEC_TAC (`v:num`, `v:num`) THEN SPEC_TAC (`a:word64`, `a:word64`) THEN
  SUBGOAL_THEN `!n a v. x64_load n m a = SOME v ==> v < 256 EXP n`
    (fun h -> MATCH_ACCEPT_TAC (SPEC `4` h)) THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[x64_load; EXP] THENL
   [REWRITE_TAC[injectivity "option"] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
    CONV_TAC NUM_REDUCE_CONV;
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `b:byte8` SUBST1_TAC)
      (ISPEC `(m:word64->byte8 option) a` X64_OPTION_CASES) THEN
    REWRITE_TAC[distinctness "option"] THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `rest:num` (fun h -> ASSUME_TAC h THEN SUBST1_TAC h))
      (ISPEC `x64_load n (m:word64->byte8 option) (w64_add a (W64 1))` X64_OPTION_CASES) THEN
    REWRITE_TAC[distinctness "option"; injectivity "option"] THEN
    DISCH_THEN (SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `rest < 256 EXP n` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `w64_add a (W64 1)` THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `U8 b < 256` ASSUME_TAC THENL [REWRITE_TAC[GSYM BYTE8_MOD; U8_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `SUC rest <= 256 EXP n` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM LT_SUC_LE; LT_SUC]; ALL_TAC] THEN
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `256 + 256 * rest` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[LT_ADD_RCANCEL];
      SUBGOAL_THEN `256 + 256 * rest = 256 * SUC rest` SUBST1_TAC THENL
       [REWRITE_TAC[MULT_CLAUSES] THEN TRY (MATCH_ACCEPT_TAC ADD_SYM) THEN REFL_TAC;
        ASM_REWRITE_TAC[LE_MULT_LCANCEL]]]]);;

(* Generic 32-bit `MOV r32, EBP` zero-extension helper *)
let X64_MOV32_REG_EBP = prove
 (`!d r k.
     x64_read_rm_all 4 d (XReg RBP) (\v d'. x64_write_rm_all 4 d' (XReg r) v k) <=>
     k (x64_set_reg d r (W64 (x64_low_reg d RBP)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_read_rm_all; x64_write_rm_all; x64_low_reg; x64_lo32] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `bytes_modulus 4 = 4294967296` SUBST1_TAC THENL
   [REWRITE_TAC[num_CONV `4`; num_CONV `3`; num_CONV `2`; ONE; bytes_modulus] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `U64 (x64_regs d RBP) MOD 4294967296 < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `4294967296` THEN CONJ_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[U64_W64] THEN ASM_SIMP_TAC[MOD_LT] THEN REWRITE_TAC[MOD_MOD_REFL]);;

(* 10-step regular-file & positive-size guard (`X64MainMapGuard.v`): `1498409` -> `1498498` / `1498444` *)
let X64_MAIN_MAP_GUARD = prove
 (`!bias d mode size Q.
     x64_map_at (x64_dmem d) bias /\
     x64_load 4 (x64_dmem d) (w64_offset (x64_regs d RSP) 64) = SOME mode /\
     x64_load 8 (x64_dmem d) (w64_offset (x64_regs d RSP) 88) = SOME (U64 size) /\
     (!af1 af2 af3. Q (MK_x64_state (x64_guard_data d mode size af1 af2 af3)
                        (W64 ((if ~x64_eligible mode size then 1498498 else 1498444) + bias)))) ==>
     x64_terminates x64_map_step Q (MK_x64_state d (W64 (1498409 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_MAP_SLICES (ASSUME `x64_map_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `mode < 4294967296` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_LOAD4_LT THEN
    MAP_EVERY EXISTS_TAC [`x64_dmem d`; `w64_offset (x64_regs d RSP) 64`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* Step 1: MOV EAX, 61440 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_MAP_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_MAP_STEP_LIFT_OUTPUT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498409 + bias)) 15 = APPEND x64_file_mask r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_file_mask; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_FILE_MASK_NONE; X64_DECODE_EXTRA_FILE_MASK;
                  x64_run_extra_all; x64_lo32; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_mask_ready] THEN
  (* Step 2: AND EAX, [RSP+64] *)
  MATCH_MP_TAC X64_MAP_SCALAR_STEP THEN
  MAP_EVERY EXISTS_TAC [`1498418`; `x64_load_mode`; `XAndMem32 RAX (MK_addr RSP NONE (W64 64))`; `4`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_load_mode; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[X64_FRESH_LOAD_MODE];
    REWRITE_TAC[X64_DECODE_SCALAR_LOAD_MODE];
    REWRITE_TAC[x64_mask_ready; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[x64_run_scalar_all; x64_read_mem_all; x64_eval_addr;
              U64_W64; WORD64_MOD; ADD_CLAUSES; GSYM w64_offset] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM w64_offset] THEN
  SUBGOAL_THEN `x64_load 4 (x64_dmem (x64_mask_ready d)) (w64_offset (x64_regs (x64_mask_ready d) RSP) 64) = SOME mode`
    SUBST1_TAC THENL
   [REWRITE_TAC[x64_mask_ready; X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  X_GEN_TAC `af1:bool` THEN REWRITE_TAC[GSYM x64_mode_masked] THEN
  (* Step 3: CMP EAX, 32768 *)
  MATCH_MP_TAC X64_MAP_SCALAR_STEP THEN
  MAP_EVERY EXISTS_TAC [`1498423`; `x64_cmp_file`; `XCmpAcc 32768`; `5`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_cmp_file; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[X64_FRESH_CMP_FILE];
    REWRITE_TAC[X64_DECODE_SCALAR_CMP_FILE];
    REWRITE_TAC[x64_mode_masked; x64_and_memory; x64_mask_ready; x64_narrow_result;
                X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[x64_run_scalar_all; GSYM x64_mode_checked] THEN
  (* Step 4: SETE AL *)
  MATCH_MP_TAC X64_MAP_SCALAR_STEP THEN
  MAP_EVERY EXISTS_TAC [`1498426`; `x64_save_regular`; `XSetByte CE RAX`; `3`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_save_regular; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[X64_FRESH_SAVE_REGULAR];
    REWRITE_TAC[X64_DECODE_SCALAR_SAVE_REGULAR];
    REWRITE_TAC[x64_mode_checked; x64_cmp_acc; x64_mode_masked; x64_and_memory; x64_mask_ready;
                x64_narrow_result; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[x64_run_scalar_all; GSYM x64_mode_result] THEN
  ABBREV_TAC `dm = x64_mode_result d mode af1` THEN
  SUBGOAL_THEN `x64_dmem dm = x64_dmem d /\ x64_regs dm RSP = x64_regs d RSP`
    (CONJUNCTS_THEN ASSUME_TAC) THENL
   [EXPAND_TAC "dm" THEN
    REWRITE_TAC[x64_mode_result; x64_set_cond; x64_put_low; x64_mode_checked; x64_cmp_acc;
                x64_mode_masked; x64_and_memory; x64_mask_ready; x64_narrow_result;
                X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS; X64_REGS_SET_REG; X64_REGS_SET_FLAGS;
                distinctness "reg16"];
    ALL_TAC] THEN
  (* Step 5: MOV R14, [RSP+88] *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_MAP_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_MAP_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r5. x64_current_bytes (x64_dmem dm) (W64 (1498426 + bias)) 15 = APPEND x64_load_size r5`
    (X_CHOOSE_THEN `r5:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[x64_load_size; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_LOAD_SIZE; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                  x64_read_mem_all; x64_eval_addr; U64_W64; WORD64_MOD; ADD_CLAUSES;
                  X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM w64_offset] THEN ASM_REWRITE_TAC[W64_U64] THEN
  ABBREV_TAC `ds = x64_set_reg dm R14 size` THEN
  (* Step 6: TEST R14, R14 *)
  MATCH_MP_TAC X64_MAP_SCALAR_STEP THEN
  MAP_EVERY EXISTS_TAC [`1498434`; `x64_test_size`; `XScalarExtra (XTestSelf R14)`; `3`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_test_size; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[X64_FRESH_TEST_SIZE];
    REWRITE_TAC[X64_DECODE_SCALAR_TEST_SIZE];
    EXPAND_TAC "ds" THEN ASM_REWRITE_TAC[X64_DMEM_SET_REG];
    ALL_TAC] THEN
  REWRITE_TAC[x64_run_scalar_all; x64_run_extra_all; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  X_GEN_TAC `af2:bool` THEN REWRITE_TAC[GSYM x64_size_flags] THEN
  (* Step 7: SETG CL *)
  MATCH_MP_TAC X64_MAP_SCALAR_STEP THEN
  MAP_EVERY EXISTS_TAC [`1498437`; `x64_save_positive`; `XSetByte CG RCX`; `3`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_save_positive; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[X64_FRESH_SAVE_POSITIVE];
    REWRITE_TAC[X64_DECODE_SCALAR_SAVE_POSITIVE];
    REWRITE_TAC[x64_size_flags; X64_DMEM_SET_FLAGS] THEN EXPAND_TAC "ds" THEN
    ASM_REWRITE_TAC[X64_DMEM_SET_REG];
    ALL_TAC] THEN
  REWRITE_TAC[x64_run_scalar_all; GSYM x64_size_result] THEN
  SUBGOAL_THEN `x64_size_result ds af2 = x64_marked d mode size af1 af2` SUBST1_TAC THENL
   [EXPAND_TAC "ds" THEN EXPAND_TAC "dm" THEN REWRITE_TAC[x64_marked]; ALL_TAC] THEN
  (* Step 8: AND CL, AL *)
  MATCH_MP_TAC X64_MAP_SCALAR_STEP THEN
  MAP_EVERY EXISTS_TAC [`1498439`; `x64_combine_bits`; `XAndByte RCX RAX`; `2`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_combine_bits; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[X64_FRESH_COMBINE_BITS];
    REWRITE_TAC[X64_DECODE_SCALAR_COMBINE_BITS];
    REWRITE_TAC[x64_marked; x64_size_result; x64_set_cond; x64_put_low; x64_size_flags;
                X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[x64_run_scalar_all] THEN X_GEN_TAC `af3:bool` THEN
  REWRITE_TAC[GSYM x64_combined] THEN
  (* Step 9: CMP CL, 1 *)
  MATCH_MP_TAC X64_MAP_SCALAR_STEP THEN
  MAP_EVERY EXISTS_TAC [`1498442`; `x64_require_one`; `XCmpByte RCX 1`; `3`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_require_one; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[X64_FRESH_REQUIRE_ONE];
    REWRITE_TAC[X64_DECODE_SCALAR_REQUIRE_ONE];
    REWRITE_TAC[x64_combined; x64_and_bytes; x64_put_low; x64_marked; x64_size_result;
                x64_set_cond; x64_size_flags; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[x64_run_scalar_all; GSYM x64_decision; GSYM x64_guard_data] THEN
  (* Step 10: JNE +54 -> 1498498 or 1498444 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_MAP_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_MAP_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r10. x64_current_bytes (x64_dmem (x64_guard_data d mode size af1 af2 af3)) (W64 (1498442 + bias)) 15 =
                      APPEND x64_to_fallback r10`
    (X_CHOOSE_THEN `r10:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_guard_data; x64_decision; x64_cmp_low; x64_combined; x64_and_bytes;
                  x64_put_low; x64_marked; x64_size_result; x64_set_cond; x64_size_flags;
                  LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[x64_to_fallback; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_TO_FALLBACK; X64_TO_FALLBACK_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `1498442 + 2 = 1498444` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1498444 + bias) + 54 = 1498498 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1498444 + bias) + 54 = (1498444 + 54) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_test_cond CNE (x64_stat (x64_guard_data d mode size af1 af2 af3)) <=> ~x64_eligible mode size`
    SUBST1_TAC THENL
   [REWRITE_TAC[x64_guard_data] THEN MATCH_MP_TAC X64_MAP_FLAGS_CLASSIFIED THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC X64_TERMINATES_BASE THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`af1:bool`; `af2:bool`; `af3:bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

(* 7-step `mmap@PLT` call (`X64MainMapCall.v`): `1498444 + bias` -> `2633344 + bias` *)
let X64_MAIN_MAP_CALL = prove
 (`!bias d slotOld Q.
     x64_map_at (x64_dmem d) bias /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     (!af1 af2. Q (MK_x64_state (x64_map_call_state bias d af1 af2) (W64 (2633344 + bias)))) ==>
     x64_terminates x64_map_step Q (MK_x64_state d (W64 (1498444 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_MAP_SLICES (ASSUME `x64_map_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: XOR EDI, EDI *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_MAP_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_MAP_STEP_LIFT_OUTPUT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498444 + bias)) 15 = APPEND x64_no_address r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_no_address; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_NO_ADDRESS_NONE; X64_DECODE_EXTRA_NO_ADDRESS;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af1:bool` THEN
  ABBREV_TAC `da = x64_narrow_result d RDI 0 af1` THEN
  (* Step 2: MOV RSI, R14 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_MAP_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_MAP_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  MATCH_MP_TAC X64_NUMERIC_MOVE_STEP THEN
  MAP_EVERY EXISTS_TAC [`x64_length_arg`; `RSI`; `R14`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[X64_DECODE_LENGTH_ARG];
    EXPAND_TAC "da" THEN REWRITE_TAC[x64_narrow_result; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_length_arg; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[X64_W64_SITE_OFFSET] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ABBREV_TAC `dn = x64_set_reg da RSI (x64_regs da R14)` THEN
  (* Step 3: MOV EDX, 1 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_MAP_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_MAP_STEP_LIFT_OUTPUT THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem dn) (W64 (1498449 + bias)) 15 = APPEND x64_prot_read r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "dn" THEN EXPAND_TAC "da" THEN
      REWRITE_TAC[x64_narrow_result; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_prot_read; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_PROT_READ_NONE; X64_DECODE_EXTRA_PROT_READ;
                  x64_run_extra_all; x64_lo32; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ABBREV_TAC `dp = x64_set_reg dn RDX (W64 1)` THEN
  (* Step 4: MOV ECX, 2 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_MAP_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_MAP_STEP_LIFT_OUTPUT THEN
  SUBGOAL_THEN `?r4. x64_current_bytes (x64_dmem dp) (W64 (1498454 + bias)) 15 = APPEND x64_map_private r4`
    (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "dp" THEN EXPAND_TAC "dn" THEN EXPAND_TAC "da" THEN
      REWRITE_TAC[x64_narrow_result; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_map_private; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_MAP_PRIVATE_NONE; X64_DECODE_EXTRA_MAP_PRIVATE;
                  x64_run_extra_all; x64_lo32; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_set_reg dp RCX (W64 2) = x64_first_four d af1` SUBST1_TAC THENL
   [EXPAND_TAC "dp" THEN EXPAND_TAC "dn" THEN EXPAND_TAC "da" THEN
    REWRITE_TAC[x64_first_four; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REFL_TAC;
    ALL_TAC] THEN
  (* Step 5: MOV R8D, EBP *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_MAP_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_MAP_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r5. x64_current_bytes (x64_dmem (x64_first_four d af1)) (W64 (1498459 + bias)) 15 =
                     APPEND x64_map_fd r5`
    (X_CHOOSE_THEN `r5:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_first_four; x64_narrow_result; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_map_fd; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_MAP_FD; x64_interp_all; X64_MOV32_REG_EBP; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_fd_arg] THEN
  (* Step 6: XOR R9D, R9D *)
  MATCH_MP_TAC X64_MAP_SCALAR_STEP THEN
  MAP_EVERY EXISTS_TAC [`1498465`; `x64_no_offset`; `XScalarExtra (XZero32 R9)`; `3`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_no_offset; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[X64_FRESH_NO_OFFSET];
    REWRITE_TAC[X64_DECODE_SCALAR_NO_OFFSET];
    REWRITE_TAC[x64_fd_arg; x64_first_four; x64_narrow_result; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[x64_run_scalar_all; x64_run_extra_all; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  X_GEN_TAC `af2:bool` THEN REWRITE_TAC[GSYM x64_map_args] THEN
  (* Step 7: CALL mmap@PLT -> 2633344 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_MAP_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_MAP_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r7. x64_current_bytes (x64_dmem (x64_map_args d af1 af2)) (W64 (1498465 + bias)) 15 =
                     APPEND x64_map_call_code r7`
    (X_CHOOSE_THEN `r7:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_map_args; x64_fd_arg; x64_first_four; x64_narrow_result; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_map_call_code; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_MAP_CALL; X64_MAP_CALL_TARGET; x64_interp_all;
                  x64_write_mem_all; X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `1498465 + 5 = 1498470` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1498470 + bias) + 1134874 = 2633344 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1498470 + bias) + 1134874 = (1498470 + 1134874) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[X64_DMEM_SET_REG] THEN
  SUBGOAL_THEN
    `x64_load 8 (x64_dmem (x64_map_args d af1 af2))
       (w64_sub (x64_regs (x64_map_args d af1 af2) RSP) (W64 8)) = SOME slotOld` SUBST1_TAC THENL
   [REWRITE_TAC[x64_map_args; x64_fd_arg; x64_first_four; x64_narrow_result; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS; X64_REGS_SET_REG; X64_REGS_SET_FLAGS;
                distinctness "reg16"] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[GSYM x64_call_sp] THEN REWRITE_TAC[GSYM x64_call_state] THEN
  REWRITE_TAC[GSYM x64_map_call_state] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN
  FIRST_X_ASSUM (fun h -> ACCEPT_TAC (SPECL [`af1:bool`; `af2:bool`] h)));;

(* Full `fstat` return -> guard -> fallback / `mmap@PLT` routing (`X64MainMapRoute.v`) *)
let X64_MAIN_MAP_ROUTE = prove
 (`!bias sp jobs path desc sent stop p.
     sp + 48 < WORD64_MOD /\
     x64_stat_at (x64_dmem sent) bias /\
     x64_map_at (x64_dmem sent) bias /\
     x64_fstat_request bias sp jobs path desc sent /\
     x64_fstat_frame bias sp sent stop p ==>
     (~(x64_low_reg stop RAX = 0) ==>
      x64_terminates x64_map_step
        (\u. x64_pc u = W64 (1498498 + bias) /\
             x64_fallback_state sp jobs path desc (x64_dmem stop) (x64_machine u))
        (MK_x64_state stop p)) /\
     (x64_low_reg stop RAX = 0 ==>
      !mode size.
        x64_stat_fields sp (x64_dmem stop) mode size ==>
        (~x64_eligible mode size ==>
         x64_terminates x64_map_step
           (\u. x64_pc u = W64 (1498498 + bias) /\
                x64_fallback_state sp jobs path desc (x64_dmem stop) (x64_machine u) /\
                x64_regs (x64_machine u) R14 = size)
           (MK_x64_state stop p)) /\
        (x64_eligible mode size ==>
         x64_terminates x64_map_step
           (\u. x64_pc u = W64 (2633344 + bias) /\
                x64_map_request bias sp jobs path desc size (x64_machine u) /\
                x64_dmem (x64_machine u) =
                  x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498470 + bias))))
           (MK_x64_state stop p)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `x64_map_at (x64_dmem stop) bias` ASSUME_TAC THENL
   [REWRITE_TAC[x64_map_at] THEN
    MATCH_MP_TAC (SPECL [`bias:num`; `sent:x64_data`; `stop:x64_data`; `p:word64`] X64_RET_FRAME_PRESERVES_BELOW) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC (ASSUME `x64_fstat_frame bias sp sent stop p`) THEN
      REWRITE_TAC[x64_fstat_frame] THEN DISCH_THEN (ACCEPT_TAC o CONJUNCT1);
      MP_TAC (ASSUME `x64_map_at (x64_dmem sent) bias`) THEN REWRITE_TAC[x64_map_at];
      REWRITE_TAC[X64_LEN_MAP_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MP_TAC (SPECL [`bias:num`; `sp:num`; `jobs:word64`; `path:word64`; `desc:word64`;
                 `sent:x64_data`; `stop:x64_data`; `p:word64`] X64_MAIN_STAT_RETURN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (ASSUME_TAC o MATCH_MP X64_MAP_TERMINATES_LIFT_ARGV) THEN
  CONJ_TAC THENL
   [(* fstat != 0 -> fallback 1498498 + bias *)
    DISCH_TAC THEN
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC
      `\u. ?af. u = MK_x64_state (x64_tested_rax (x64_ret_data stop) af)
                      (W64 ((if ~(x64_low_reg stop RAX = 0) then 1498498 else 1498409) + bias)) /\
                x64_regs (x64_machine u) RBP = desc /\
                x64_regs (x64_machine u) R12 = path /\
                x64_regs (x64_machine u) RSP = W64 (sp + 8) /\
                x64_load 8 (x64_dmem (x64_machine u)) (W64 (sp + 40)) = SOME (U64 jobs) /\
                x64_dmem (x64_machine u) = x64_dmem stop /\
                x64_load 8 (x64_dmem (x64_machine u)) (x64_call_sp (x64_machine u)) =
                  SOME (U64 (W64 (1498405 + bias)))` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `u0:x64_state` THEN BETA_TAC THEN
    DISCH_THEN (X_CHOOSE_THEN `af:bool` (fun h ->
      let heq = CONJUNCT1 h in
      SUBST1_TAC heq THEN
      MAP_EVERY (ASSUME_TAC o REWRITE_RULE[heq; x64_machine]) (CONJUNCTS (CONJUNCT2 h)))) THEN
    MATCH_MP_TAC X64_TERMINATES_BASE THEN BETA_TAC THEN
    REWRITE_TAC[x64_pc; x64_machine; x64_fallback_state] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `U64 (W64 (1498405 + bias))` THEN FIRST_ASSUM ACCEPT_TAC];
    (* fstat = 0 -> run 10-step guard *)
    DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[x64_stat_fields] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN
      `x64_terminates x64_map_step
         (\u. ?d0 af1 af2 af3.
                u = MK_x64_state (x64_guard_data d0 mode size af1 af2 af3)
                      (W64 ((if ~x64_eligible mode size then 1498498 else 1498444) + bias)) /\
                x64_regs (x64_machine u) RBP = desc /\
                x64_regs (x64_machine u) R12 = path /\
                x64_regs (x64_machine u) R14 = size /\
                x64_regs (x64_machine u) RSP = W64 (sp + 8) /\
                x64_dmem (x64_machine u) = x64_dmem stop /\
                x64_load 8 (x64_dmem stop) (W64 (sp + 40)) = SOME (U64 jobs) /\
                x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498405 + bias))))
         (MK_x64_state stop p)` ASSUME_TAC THENL
     [MATCH_MP_TAC X64_TERMINATES_BIND THEN
      EXISTS_TAC
        `\u. ?af. u = MK_x64_state (x64_tested_rax (x64_ret_data stop) af)
                        (W64 ((if ~(x64_low_reg stop RAX = 0) then 1498498 else 1498409) + bias)) /\
                  x64_regs (x64_machine u) RBP = desc /\
                  x64_regs (x64_machine u) R12 = path /\
                  x64_regs (x64_machine u) RSP = W64 (sp + 8) /\
                  x64_load 8 (x64_dmem (x64_machine u)) (W64 (sp + 40)) = SOME (U64 jobs) /\
                  x64_dmem (x64_machine u) = x64_dmem stop /\
                  x64_load 8 (x64_dmem (x64_machine u)) (x64_call_sp (x64_machine u)) =
                    SOME (U64 (W64 (1498405 + bias)))` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `u0:x64_state` THEN BETA_TAC THEN
      DISCH_THEN (X_CHOOSE_THEN `af:bool` (fun h ->
        let heq = CONJUNCT1 h in
        SUBST1_TAC heq THEN
        MAP_EVERY (ASSUME_TAC o REWRITE_RULE[heq; x64_machine]) (CONJUNCTS (CONJUNCT2 h)))) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `dt = x64_tested_rax (x64_ret_data stop) af` THEN
      SUBGOAL_THEN
        `x64_load 8 (x64_dmem stop) (W64 (sp + 40)) = SOME (U64 jobs) /\
         x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498405 + bias)))`
        (CONJUNCTS_THEN ASSUME_TAC) THENL
       [CONJ_TAC THENL
         [MP_TAC (ASSUME `x64_load 8 (x64_dmem dt) (W64 (sp + 40)) = SOME (U64 jobs)`) THEN
          REWRITE_TAC[ASSUME `x64_dmem dt = x64_dmem stop`];
          SUBGOAL_THEN `x64_call_sp dt = W64 sp` (fun h ->
            MP_TAC (ASSUME `x64_load 8 (x64_dmem dt) (x64_call_sp dt) = SOME (U64 (W64 (1498405 + bias)))`) THEN
            REWRITE_TAC[ASSUME `x64_dmem dt = x64_dmem stop`; h]) THEN
          REWRITE_TAC[x64_call_sp] THEN ASM_REWRITE_TAC[X64_W64_SUB_8]];
        ALL_TAC] THEN
      MATCH_MP_TAC (SPECL [`bias:num`; `dt:x64_data`; `mode:num`; `size:word64`] X64_MAIN_MAP_GUARD) THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[X64_W64_OFFSET_W64; GSYM ADD_ASSOC] THEN
        SUBGOAL_THEN `8 + 64 = 72` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC];
        ASM_REWRITE_TAC[X64_W64_OFFSET_W64; GSYM ADD_ASSOC] THEN
        SUBGOAL_THEN `8 + 88 = 96` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC];
        REPEAT GEN_TAC THEN BETA_TAC THEN
        MAP_EVERY EXISTS_TAC [`dt:x64_data`; `af1:bool`; `af2:bool`; `af3:bool`] THEN
        REWRITE_TAC[x64_machine; x64_guard_data; x64_decision; x64_cmp_low; x64_combined;
                    x64_and_bytes; x64_put_low; x64_marked; x64_size_result; x64_set_cond;
                    x64_size_flags; x64_mode_result; x64_mode_checked; x64_cmp_acc;
                    x64_mode_masked; x64_and_memory; x64_mask_ready; x64_narrow_result;
                    LET_DEF; LET_END_DEF] THEN
        CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
        REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_FLAGS; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS;
                    distinctness "reg16"] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [(* ~eligible -> fallback 1498498 + bias *)
      DISCH_TAC THEN
      MATCH_MP_TAC X64_TERMINATES_BIND THEN
      EXISTS_TAC
        `\u. ?d0 af1 af2 af3.
               u = MK_x64_state (x64_guard_data d0 mode size af1 af2 af3)
                     (W64 ((if ~x64_eligible mode size then 1498498 else 1498444) + bias)) /\
               x64_regs (x64_machine u) RBP = desc /\
               x64_regs (x64_machine u) R12 = path /\
               x64_regs (x64_machine u) R14 = size /\
               x64_regs (x64_machine u) RSP = W64 (sp + 8) /\
               x64_dmem (x64_machine u) = x64_dmem stop /\
               x64_load 8 (x64_dmem stop) (W64 (sp + 40)) = SOME (U64 jobs) /\
               x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498405 + bias)))` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN
      DISCH_THEN (X_CHOOSE_THEN `d0:x64_data` (X_CHOOSE_THEN `af1:bool` (X_CHOOSE_THEN `af2:bool`
        (X_CHOOSE_THEN `af3:bool` (fun h ->
          let heq = CONJUNCT1 h in
          SUBST1_TAC heq THEN
          MAP_EVERY (ASSUME_TAC o REWRITE_RULE[heq; x64_machine]) (CONJUNCTS (CONJUNCT2 h))))))) THEN
      MATCH_MP_TAC X64_TERMINATES_BASE THEN BETA_TAC THEN
      ASM_REWRITE_TAC[x64_pc; x64_machine; x64_fallback_state; x64_call_sp; X64_W64_SUB_8] THEN
      EXISTS_TAC `U64 (W64 (1498405 + bias))` THEN REFL_TAC;
      (* eligible -> 7-step mmap@PLT call at 2633344 + bias *)
      DISCH_TAC THEN
      MATCH_MP_TAC X64_TERMINATES_BIND THEN
      EXISTS_TAC
        `\u. ?d0 af1 af2 af3.
               u = MK_x64_state (x64_guard_data d0 mode size af1 af2 af3)
                     (W64 ((if ~x64_eligible mode size then 1498498 else 1498444) + bias)) /\
               x64_regs (x64_machine u) RBP = desc /\
               x64_regs (x64_machine u) R12 = path /\
               x64_regs (x64_machine u) R14 = size /\
               x64_regs (x64_machine u) RSP = W64 (sp + 8) /\
               x64_dmem (x64_machine u) = x64_dmem stop /\
               x64_load 8 (x64_dmem stop) (W64 (sp + 40)) = SOME (U64 jobs) /\
               x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498405 + bias)))` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN
      DISCH_THEN (X_CHOOSE_THEN `d0:x64_data` (X_CHOOSE_THEN `af1:bool` (X_CHOOSE_THEN `af2:bool`
        (X_CHOOSE_THEN `af3:bool` (fun h ->
          let heq = CONJUNCT1 h in
          SUBST1_TAC heq THEN
          MAP_EVERY (ASSUME_TAC o REWRITE_RULE[heq; x64_machine]) (CONJUNCTS (CONJUNCT2 h))))))) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `dg = x64_guard_data d0 mode size af1 af2 af3` THEN
      SUBGOAL_THEN `x64_call_sp dg = W64 sp` ASSUME_TAC THENL
       [REWRITE_TAC[x64_call_sp] THEN ASM_REWRITE_TAC[X64_W64_SUB_8]; ALL_TAC] THEN
      MATCH_MP_TAC (SPECL [`bias:num`; `dg:x64_data`; `U64 (W64 (1498405 + bias))`] X64_MAIN_MAP_CALL) THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        REPEAT GEN_TAC THEN BETA_TAC THEN
        REWRITE_TAC[x64_pc; x64_machine; x64_map_request; x64_map_call_state; x64_call_state;
                    x64_map_args; x64_fd_arg; x64_first_four; x64_narrow_result; x64_low_reg;
                    LET_DEF; LET_END_DEF] THEN
        CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
        REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM; X64_REGS_SET_FLAGS;
                    X64_DMEM_SET_REG; X64_DMEM_SET_MEM; X64_DMEM_SET_FLAGS;
                    x64_call_sp; distinctness "reg16"] THEN
        REWRITE_TAC[GSYM x64_call_sp] THEN ASM_REWRITE_TAC[X64_LOAD_STORE_WORD] THEN
        REWRITE_TAC[GSYM x64_seed] THEN
        TRANS_TAC EQ_TRANS `x64_load 8 (x64_dmem stop) (W64 (sp + 40))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC X64_SEED_LOCAL_DISJOINT THEN REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 48` THEN
            ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
            SUBGOAL_THEN `(sp + 40) + 8 = sp + 48` SUBST1_TAC THENL
             [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
              FIRST_ASSUM ACCEPT_TAC];
            DISJ1_TAC THEN REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
          FIRST_ASSUM ACCEPT_TAC]]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: `X64MainMapReturn.v`, `X64MainCloseDecode.v`, `X64MainClose.v`    *)
(* ------------------------------------------------------------------------- *)
let x64_cmp_failed      = new_definition `x64_cmp_failed      : byte8 list = MAP B8 [72; 131; 248; 255]`;;
let x64_jump_failed     = new_definition `x64_jump_failed     : byte8 list = MAP B8 [116; 22]`;;
let x64_save_mapping    = new_definition `x64_save_mapping    : byte8 list = MAP B8 [73; 137; 199]`;;
let x64_copy_descriptor = new_definition `x64_copy_descriptor : byte8 list = MAP B8 [137; 239]`;;
let x64_close_call_code = new_definition `x64_close_call_code : byte8 list = MAP B8 [232; 26; 81; 17; 0]`;;

let x64_close_text = new_definition
 `x64_close_text : byte8 list =
    APPEND x64_cmp_failed
      (APPEND x64_jump_failed
        (APPEND x64_save_mapping
          (APPEND x64_copy_descriptor x64_close_call_code)))`;;

let x64_close_at = new_definition
 `x64_close_at (m:word64->byte8 option) (bias:num) <=>
    x64_bytes_at m (W64 (1498470 + bias)) x64_close_text`;;

let x64_map_failed_word = new_definition
 `x64_map_failed_word : word64 = W64 (WORD64_MOD - 1)`;;

let x64_checked_map = new_definition
 `x64_checked_map (d:x64_data) : x64_data =
    x64_set_flags d (x64_sub_flags (x64_regs d RAX) x64_map_failed_word
                       (w64_sub (x64_regs d RAX) x64_map_failed_word))`;;

let x64_copied_fd = new_definition
 `x64_copied_fd (d:x64_data) : x64_data = x64_set_reg d RDI (W64 (x64_low_reg d RBP))`;;

let x64_with_mapping = new_definition
 `x64_with_mapping (d:x64_data) : x64_data = x64_set_reg d R15 (x64_regs d RAX)`;;

let x64_close_args = new_definition
 `x64_close_args (d:x64_data) : x64_data = x64_copied_fd (x64_with_mapping d)`;;

let x64_close_call_state = new_definition
 `x64_close_call_state (bias:num) (d:x64_data) : x64_data =
    x64_call_state (x64_close_args d) (W64 (1498486 + bias))`;;

let x64_map_frame = new_definition
 `x64_map_frame (bias:num) (sp:num) (sent:x64_data) (stop:x64_data) (p:word64) <=>
    x64_fstat_frame bias sp sent stop p /\
    x64_regs stop R14 = x64_regs sent R14`;;

let x64_close_return_site = new_definition
 `x64_close_return_site (mapped:bool) : num = if mapped then 1498486 else 1498697`;;

let x64_close_at_call = new_definition
 `x64_close_at_call (mapped:bool) (bias:num) (sp:num) (jobs:word64) (desc:word64)
                    (size:word64) (ptr:word64) (out:x64_data) <=>
    x64_regs out RDI = W64 (x64_lo32 (U64 desc)) /\
    x64_regs out R14 = size /\
    x64_regs out R15 = ptr /\
    x64_regs out RSP = W64 sp /\
    x64_load 8 (x64_dmem out) (x64_regs out RSP) = SOME (U64 (W64 (x64_close_return_site mapped + bias))) /\
    x64_load 8 (x64_dmem out) (W64 (sp + 40)) = SOME (U64 jobs)`;;

let x64_close_frame = new_definition
 `x64_close_frame (bias:num) (sp:num) (sent:x64_data) (stop:x64_data) (p:word64) <=>
    x64_ret_frame bias sent stop p /\
    x64_regs stop R14 = x64_regs sent R14 /\
    x64_regs stop R15 = x64_regs sent R15 /\
    x64_load 8 (x64_dmem stop) (W64 (sp + 40)) = x64_load 8 (x64_dmem sent) (W64 (sp + 40))`;;

let x64_input_ready = new_definition
 `x64_input_ready (sp:num) (jobs:word64) (size:word64) (ptr:word64) (d:x64_data) <=>
    x64_regs d R14 = size /\
    x64_regs d R15 = ptr /\
    x64_regs d RSP = W64 (sp + 8) /\
    x64_load 8 (x64_dmem d) (W64 (sp + 40)) = SOME (U64 jobs) /\
    (?v. x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME v)`;;

let X64_LEN_CLOSE_TEXT = prove
 (`LENGTH x64_close_text = 16`,
  REWRITE_TAC[x64_close_text; x64_cmp_failed; x64_jump_failed; x64_save_mapping;
              x64_copy_descriptor; x64_close_call_code; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_CLOSE_TEXT = prove
 (`!f bias value old.
     elf_file_at f 1494374 x64_close_text /\
     2642696 + bias < WORD64_MOD ==>
     x64_close_at (elf_install_image f bias elf_checker_relocations value old) bias`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_close_at] THEN
  SUBGOAL_THEN `W64 (1498470 + bias) = W64 ((1494374 + 4096) + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[X64_LEN_CLOSE_TEXT] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_CLOSE_SLICES = prove
 (`!m bias.
     x64_close_at m bias ==>
     x64_bytes_at m (W64 (1498470 + bias)) x64_cmp_failed /\
     x64_bytes_at m (W64 (1498474 + bias)) x64_jump_failed /\
     x64_bytes_at m (W64 (1498476 + bias)) x64_save_mapping /\
     x64_bytes_at m (W64 (1498479 + bias)) x64_copy_descriptor /\
     x64_bytes_at m (W64 (1498481 + bias)) x64_close_call_code`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_close_at; x64_close_text; X64_BYTES_AT_APPEND; X64_W64_SITE_OFFSET] THEN
  REWRITE_TAC[x64_cmp_failed; x64_jump_failed; x64_save_mapping; x64_copy_descriptor;
              LENGTH_MAP; LENGTH] THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_cmp_failed; GSYM x64_jump_failed; GSYM x64_save_mapping;
              GSYM x64_copy_descriptor] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_DECODE_CMP_FAILED = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_cmp_failed tail) =
     SOME (XCmp (XReg RAX) (XImm x64_map_failed_word), 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_cmp_failed; x64_map_failed_word; WORD64_MOD] THEN
  tail_decode_eval_m);;

let X64_JUMP_FAILED_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_jump_failed tail) =
     w64_add (w64_offset p 2) (W64 22)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_jump_failed; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_m) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_JUMP_FAILED = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_jump_failed tail) = SOME (XJumpIf CE [], 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_jump_failed; MAP; APPEND] THEN
  step_eval_m [x64_decode_at] THEN
  step_eval_m [x64_relative_cond; x64_decode_cond; x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_m) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 116) (CONS (B8 22) tail)) = w64_add (w64_offset p 2) (W64 22)`
    SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_jump_failed; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_JUMP_FAILED_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_SAVE_MAPPING = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_save_mapping tail) = SOME (XMov64 (XReg R15) (XRM (XReg RAX)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_save_mapping] THEN tail_decode_eval_m);;

let X64_DECODE_COPY_DESCRIPTOR = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_copy_descriptor tail) = SOME (XMov32 (XReg RDI) (XReg RBP), 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_copy_descriptor] THEN tail_decode_eval_m);;

let X64_CLOSE_CALL_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_close_call_code tail) =
     w64_add (w64_offset p 5) (W64 1134874)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_close_call_code; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_m) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_CLOSE_CALL = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_close_call_code tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_close_call_code; MAP; APPEND] THEN
  step_eval_m [x64_decode_at] THEN
  step_eval_m [x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_m) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 232) (CONS (B8 26) (CONS (B8 81) (CONS (B8 17) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 1134874)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_close_call_code; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_CLOSE_CALL_TARGET));
    REWRITE_TAC[]]);;

let X64_CMP_EQUAL_W64 = prove
 (`!a b. x64_test_cond CE (x64_sub_flags a b (w64_sub a b)) <=> a = b`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_test_cond; x64_sub_flags; x64_flags_from_result; fl_zf; W64_SUB_ZERO_IFF]);;

(* 2-step `MAP_FAILED` branch: `1498470 + bias` -> `1498498` (failed) or `1498476` (ok) *)
let X64_MAIN_MAP_RESULT_BRANCH = prove
 (`!bias d Q.
     x64_close_at (x64_dmem d) bias /\
     Q (MK_x64_state (x64_checked_map d)
          (W64 ((if x64_regs d RAX = x64_map_failed_word then 1498498 else 1498476) + bias))) ==>
     x64_terminates x64_map_step Q (MK_x64_state d (W64 (1498470 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_CLOSE_SLICES (ASSUME `x64_close_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: CMP RAX, -1 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_MAP_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_MAP_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498470 + bias)) 15 = APPEND x64_cmp_failed r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_cmp_failed; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_CMP_FAILED; x64_interp_all; x64_read_op_all; X64_READ_REG64;
                  X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_checked_map] THEN
  (* Step 2: JE +22 -> 1498498 or 1498476 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_MAP_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_MAP_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem (x64_checked_map d)) (W64 (1498474 + bias)) 15 =
                     APPEND x64_jump_failed r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_checked_map; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_jump_failed; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_JUMP_FAILED; X64_JUMP_FAILED_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `1498474 + 2 = 1498476` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1498476 + bias) + 22 = 1498498 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1498476 + bias) + 22 = (1498476 + 22) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_test_cond CE (x64_stat (x64_checked_map d)) <=> x64_regs d RAX = x64_map_failed_word`
    SUBST1_TAC THENL
   [REWRITE_TAC[x64_checked_map; x64_stat; x64_set_flags; X64_CMP_EQUAL_W64]; ALL_TAC] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC X64_TERMINATES_BASE THEN
  UNDISCH_TAC `(Q:x64_state->bool) (MK_x64_state (x64_checked_map d) (W64 ((if x64_regs d RAX = x64_map_failed_word then 1498498 else 1498476) + bias)))` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

(* 3-step `close@PLT` call after successful `mmap`: `1498476 + bias` -> `2633360 + bias` *)
let X64_MAIN_CLOSE_CALL = prove
 (`!bias d slotOld Q.
     x64_close_at (x64_dmem d) bias /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     Q (MK_x64_state (x64_close_call_state bias d) (W64 (2633360 + bias))) ==>
     x64_terminates x64_map_step Q (MK_x64_state d (W64 (1498476 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_CLOSE_SLICES (ASSUME `x64_close_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: MOV R15, RAX *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_MAP_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_MAP_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  MATCH_MP_TAC X64_NUMERIC_MOVE_STEP THEN
  MAP_EVERY EXISTS_TAC [`x64_save_mapping`; `R15`; `RAX`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[X64_DECODE_SAVE_MAPPING];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_save_mapping; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[X64_W64_SITE_OFFSET] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_with_mapping] THEN
  (* Step 2: MOV EDI, EBP *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_MAP_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_MAP_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem (x64_with_mapping d)) (W64 (1498479 + bias)) 15 =
                     APPEND x64_copy_descriptor r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_with_mapping; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_copy_descriptor; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_COPY_DESCRIPTOR; x64_interp_all; X64_MOV32_REG_EBP; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_copied_fd; GSYM x64_close_args] THEN
  (* Step 3: CALL close@PLT -> 2633360 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_MAP_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_MAP_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem (x64_close_args d)) (W64 (1498481 + bias)) 15 =
                     APPEND x64_close_call_code r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_close_args; x64_copied_fd; x64_with_mapping; X64_DMEM_SET_REG] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_close_call_code; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_CLOSE_CALL; X64_CLOSE_CALL_TARGET; x64_interp_all;
                  x64_write_mem_all; X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `1498481 + 5 = 1498486` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1498486 + bias) + 1134874 = 2633360 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1498486 + bias) + 1134874 = (1498486 + 1134874) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[X64_DMEM_SET_REG] THEN
  SUBGOAL_THEN
    `x64_load 8 (x64_dmem (x64_close_args d))
       (w64_sub (x64_regs (x64_close_args d) RSP) (W64 8)) = SOME slotOld` SUBST1_TAC THENL
   [REWRITE_TAC[x64_close_args; x64_copied_fd; x64_with_mapping;
                X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[GSYM x64_call_sp] THEN REWRITE_TAC[GSYM x64_call_state] THEN
  REWRITE_TAC[GSYM x64_close_call_state] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_ASSUM ACCEPT_TAC);;

(* Full `mmap` return routing (`X64MainMapReturn.v`): `MAP_FAILED` -> fallback, else `close@PLT` *)
let X64_MAIN_MAP_RETURN = prove
 (`!bias sp jobs path desc size sent stop p.
     sp + 48 < WORD64_MOD /\
     x64_close_at (x64_dmem sent) bias /\
     x64_map_request bias sp jobs path desc size sent /\
     x64_map_frame bias sp sent stop p ==>
     (x64_regs stop RAX = x64_map_failed_word ==>
      x64_terminates x64_map_step
        (\u. x64_pc u = W64 (1498498 + bias) /\
             x64_fallback_state sp jobs path desc (x64_dmem stop) (x64_machine u))
        (MK_x64_state stop p)) /\
     (~(x64_regs stop RAX = x64_map_failed_word) ==>
      x64_terminates x64_map_step
        (\u. x64_pc u = W64 (2633360 + bias) /\
             x64_close_at_call T bias sp jobs desc size (x64_regs stop RAX) (x64_machine u) /\
             x64_dmem (x64_machine u) =
               x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498486 + bias))))
        (MK_x64_state stop p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_map_request; x64_map_frame; x64_fstat_frame] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
      (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC)))) THEN
  SUBGOAL_THEN `x64_close_at (x64_dmem stop) bias` ASSUME_TAC THENL
   [REWRITE_TAC[x64_close_at] THEN
    MATCH_MP_TAC (SPECL [`bias:num`; `sent:x64_data`; `stop:x64_data`; `p:word64`] X64_RET_FRAME_PRESERVES_BELOW) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC (ASSUME `x64_close_at (x64_dmem sent) bias`) THEN REWRITE_TAC[x64_close_at];
      REWRITE_TAC[X64_LEN_CLOSE_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `x64_terminates x64_map_step
       (\u. u = MK_x64_state (x64_checked_map (x64_ret_data stop))
                  (W64 ((if x64_regs stop RAX = x64_map_failed_word then 1498498 else 1498476) + bias)) /\
            x64_call_sp (x64_ret_data stop) = W64 sp /\
            x64_regs (x64_ret_data stop) RSP = W64 (sp + 8) /\
            x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498470 + bias))))
       (MK_x64_state stop p)` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\u. u = MK_x64_state (x64_ret_data stop) (W64 (1498470 + bias)) /\
                    x64_call_sp (x64_ret_data stop) = W64 sp /\
                    x64_regs (x64_ret_data stop) RSP = W64 (sp + 8) /\
                    x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498470 + bias)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X64_MAP_TERMINATES_LIFT_ARGV THEN MATCH_MP_TAC X64_ARGV_TERMINATES_LIFT_TEST THEN
      MATCH_MP_TAC (SPECL [`bias:num`; `sent:x64_data`; `stop:x64_data`; `p:word64`;
                           `W64 (1498470 + bias)`] X64_POPPED_RET) THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG] THEN
      MP_TAC (REWRITE_RULE[x64_ret_frame] (ASSUME `x64_ret_frame bias sent stop p`)) THEN
      DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))) THEN
      ASM_REWRITE_TAC[W64_ADD_W64];
      X_GEN_TAC `u0:x64_state` THEN BETA_TAC THEN
      DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
      MATCH_MP_TAC X64_MAIN_MAP_RESULT_BRANCH THEN CONJ_TAC THENL
       [REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
        BETA_TAC THEN
        SUBGOAL_THEN `x64_regs (x64_ret_data stop) RAX = x64_regs stop RAX` SUBST1_TAC THENL
         [REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG; distinctness "reg16"]; ALL_TAC] THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* MAP_FAILED -> fallback 1498498 + bias *)
    DISCH_TAC THEN
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC
      `\u. u = MK_x64_state (x64_checked_map (x64_ret_data stop))
                 (W64 ((if x64_regs stop RAX = x64_map_failed_word then 1498498 else 1498476) + bias)) /\
           x64_call_sp (x64_ret_data stop) = W64 sp /\
           x64_regs (x64_ret_data stop) RSP = W64 (sp + 8) /\
           x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498470 + bias)))` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    MATCH_MP_TAC X64_TERMINATES_BASE THEN BETA_TAC THEN
    ASM_REWRITE_TAC[x64_pc; x64_machine; x64_fallback_state; x64_checked_map; x64_call_sp;
                    X64_REGS_SET_FLAGS; X64_DMEM_SET_FLAGS; X64_W64_SUB_8] THEN
    ASM_REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG; X64_DMEM_SET_REG; distinctness "reg16"] THEN
    EXISTS_TAC `U64 (W64 (1498470 + bias))` THEN REFL_TAC;
    (* Mapped successfully -> close@PLT 2633360 + bias *)
    DISCH_TAC THEN
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC
      `\u. u = MK_x64_state (x64_checked_map (x64_ret_data stop))
                 (W64 ((if x64_regs stop RAX = x64_map_failed_word then 1498498 else 1498476) + bias)) /\
           x64_call_sp (x64_ret_data stop) = W64 sp /\
           x64_regs (x64_ret_data stop) RSP = W64 (sp + 8) /\
           x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498470 + bias)))` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC (SPECL [`bias:num`; `x64_checked_map (x64_ret_data stop)`; `U64 (W64 (1498470 + bias))`] X64_MAIN_CLOSE_CALL) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x64_checked_map; x64_ret_data; X64_DMEM_SET_FLAGS; X64_DMEM_SET_REG] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_checked_map; x64_call_sp; X64_DMEM_SET_FLAGS; X64_REGS_SET_FLAGS] THEN
      REWRITE_TAC[GSYM x64_call_sp] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      BETA_TAC THEN
      REWRITE_TAC[x64_pc; x64_machine; x64_close_at_call; x64_close_return_site;
                  x64_close_call_state; x64_call_state; x64_close_args; x64_copied_fd;
                  x64_with_mapping; x64_checked_map; x64_low_reg; x64_call_sp;
                  X64_REGS_SET_REG; X64_REGS_SET_MEM; X64_REGS_SET_FLAGS;
                  X64_DMEM_SET_REG; X64_DMEM_SET_MEM; X64_DMEM_SET_FLAGS; distinctness "reg16"] THEN
      REWRITE_TAC[GSYM x64_call_sp] THEN ASM_REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG; X64_DMEM_SET_REG; distinctness "reg16";
                      X64_LOAD_STORE_WORD] THEN
      REWRITE_TAC[GSYM x64_seed] THEN
      TRANS_TAC EQ_TRANS `x64_load 8 (x64_dmem stop) (W64 (sp + 40))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC X64_SEED_LOCAL_DISJOINT THEN REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 48` THEN
          ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
          SUBGOAL_THEN `(sp + 40) + 8 = sp + 48` SUBST1_TAC THENL
           [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
            FIRST_ASSUM ACCEPT_TAC];
          DISJ1_TAC THEN REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
        ASM_REWRITE_TAC[]]]]);;

(* `X64MainCloseDecode.v` — `C6 /0` RIP-relative byte store & `REX.B MOV r32,imm32` *)
let x64_close_action_INDUCT, x64_close_action_RECURSION = define_type
  "x64_close_action = XRipByte word64 byte8 | XUpperImm reg16 num";;

let x64_decode_close = new_definition
 `x64_decode_close (xs:byte8 list) : (x64_close_action # num) option =
    match xs with
    | CONS op (CONS modrm tail) ->
        if U8 op = 198 then
          if U8 modrm = 5 then
            match x64_signed_le_w64 4 tail with
            | NONE -> NONE
            | SOME delta ->
                if 4 < LENGTH tail then SOME (XRipByte delta (EL 4 tail), 7) else NONE
          else NONE
        else if U8 op = 65 then
          let code = U8 modrm in
          if 184 <= code /\ code < 192 then
            match x64_reg_of (code - 184 + 8), x64_unsigned_le 4 tail with
            | SOME r, SOME x -> SOME (XUpperImm r x, 6)
            | _ -> NONE
          else NONE
        else NONE
    | _ -> NONE`;;

let x64_run_close_all = new_recursive_definition x64_close_action_RECURSION
 `(x64_run_close_all d n (XRipByte delta imm) (P:x64_state->bool) <=>
     x64_write_mem_all 1 d (w64_add n delta) (W64 (U8 imm))
       (\out. P (MK_x64_state out n))) /\
  (x64_run_close_all d n (XUpperImm r x) P <=>
     x64_run_extra_all d n (XImm32 r x) P)`;;

let x64_close_fresh = new_definition
 `x64_close_fresh (p:word64) (xs:byte8 list) <=>
    x64_map_fresh p xs /\ x64_decode_scalar xs = NONE`;;

let x64_close_step = new_definition
 `x64_close_step (P:x64_state->bool) (s:x64_state) <=>
    x64_map_step P s \/
    (let p = x64_pc s in
     let d = x64_machine s in
     let xs = x64_current_bytes (x64_dmem d) p 15 in
     x64_close_fresh p xs /\
     match x64_decode_close xs with
     | NONE -> F
     | SOME (op, len) -> x64_run_close_all d (w64_offset p len) op P)`;;

let X64_RUN_CLOSE_ALL_MONO = prove
 (`!op d n P Q. (!s. P s ==> Q s) ==> x64_run_close_all d n op P ==> x64_run_close_all d n op Q`,
  MATCH_MP_TAC x64_close_action_INDUCT THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_run_close_all] THEN DISCH_TAC THENL
   [REWRITE_TAC[x64_write_mem_all] THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `v:num` SUBST1_TAC)
      (ISPEC `x64_load 1 (x64_dmem d) (w64_add n a0)` X64_OPTION_CASES) THEN
    REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    DISCH_TAC THEN MATCH_MP_TAC X64_RUN_EXTRA_MONO THEN
    EXISTS_TAC `P:x64_state->bool` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_CLOSE_STEP_MONO = prove
 (`!P Q. (!t. P t ==> Q t) ==> (!s. x64_close_step P s ==> x64_close_step Q s)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun hpq ->
    X_GEN_TAC `s:x64_state` THEN
    REWRITE_TAC[x64_close_step; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    DISCH_THEN (DISJ_CASES_THEN2
      (fun h -> DISJ1_TAC THEN
                ACCEPT_TAC (MP (SPEC `s:x64_state` (MP (SPECL [`P:x64_state->bool`; `Q:x64_state->bool`] X64_MAP_STEP_MONO) hpq)) h))
      (fun h -> DISJ2_TAC THEN CONJ_TAC THENL
                 [ACCEPT_TAC (CONJUNCT1 h);
                  MP_TAC (CONJUNCT2 h) THEN
                  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `pr:x64_close_action#num` SUBST1_TAC)
                    (ISPEC `x64_decode_close (x64_current_bytes (x64_dmem (x64_machine s)) (x64_pc s) 15)`
                      X64_OPTION_CASES) THENL
                   [REWRITE_TAC[];
                    STRUCT_CASES_TAC (ISPEC `pr:x64_close_action#num` PAIR_SURJECTIVE) THEN
                    REWRITE_TAC[] THEN MATCH_MP_TAC X64_RUN_CLOSE_ALL_MONO THEN
                    ACCEPT_TAC hpq]]))));;

let X64_CLOSE_STEP_LIFT_MAP = prove
 (`!P s. x64_map_step P s ==> x64_close_step P s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_close_step] THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_CLOSE_STEP_LIFT_OUTPUT = prove
 (`!P s. x64_output_step P s ==> x64_close_step P s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_CLOSE_STEP_LIFT_MAP THEN
  MATCH_MP_TAC X64_MAP_STEP_LIFT_OUTPUT THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_CLOSE_TERMINATES_LIFT_MAP = prove
 (`!Q s. x64_terminates x64_map_step Q s ==> x64_terminates x64_close_step Q s`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun hterm ->
    REWRITE_TAC[x64_terminates] THEN X_GEN_TAC `R:x64_state->bool` THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MP_TAC hterm THEN REWRITE_TAC[x64_terminates] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `u:x64_state` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC X64_CLOSE_STEP_LIFT_MAP THEN
      FIRST_ASSUM ACCEPT_TAC]));;

let X64_CLOSE_ACTION_STEP = prove
 (`!bias a k d xs op n Q.
     LENGTH xs <= 15 /\
     a + n = k /\
     (!tail. x64_close_fresh (W64 (a + bias)) (APPEND xs tail)) /\
     (!tail. x64_decode_close (APPEND xs tail) = SOME (op, n)) /\
     x64_bytes_at (x64_dmem d) (W64 (a + bias)) xs /\
     x64_run_close_all d (W64 (k + bias)) op (x64_terminates x64_close_step Q) ==>
     x64_terminates x64_close_step Q (MK_x64_state d (W64 (a + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CLOSE_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN `?tail. x64_current_bytes (x64_dmem d) (W64 (a + bias)) 15 = APPEND xs tail`
    (X_CHOOSE_THEN `tail:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[x64_close_step; x64_pc; x64_machine; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN DISJ2_TAC THEN
  ASM_REWRITE_TAC[X64_W64_SITE_OFFSET]);;

(* `X64MainClose.v` — 12-byte `exitText` at `1498486 + bias` & unified `close` return *)
let x64_set_mapped = new_definition `x64_set_mapped : byte8 list = MAP B8 [198; 5; 91; 117; 17; 0; 1]`;;
let x64_to_region  = new_definition `x64_to_region  : byte8 list = MAP B8 [233; 199; 0; 0; 0]`;;

let x64_exit_text = new_definition
 `x64_exit_text : byte8 list = APPEND x64_set_mapped x64_to_region`;;

let x64_exit_at = new_definition
 `x64_exit_at (m:word64->byte8 option) (bias:num) <=>
    x64_bytes_at m (W64 (1498486 + bias)) x64_exit_text`;;

let x64_mapped_indicator = new_definition
 `x64_mapped_indicator (bias:num) : word64 = W64 (2642648 + bias)`;;

let x64_marked_mem = new_definition
 `x64_marked_mem (bias:num) (m:word64->byte8 option) : word64->byte8 option =
    put_byte m (x64_mapped_indicator bias) (B8 1)`;;

let x64_close_result_mem = new_definition
 `x64_close_result_mem (mapped:bool) (bias:num) (m:word64->byte8 option) : word64->byte8 option =
    if mapped then x64_marked_mem bias m else m`;;

let X64_LEN_EXIT_TEXT = prove
 (`LENGTH x64_exit_text = 12`,
  REWRITE_TAC[x64_exit_text; x64_set_mapped; x64_to_region; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_EXIT_TEXT = prove
 (`!f bias value old.
     elf_file_at f 1494390 x64_exit_text /\
     2642696 + bias < WORD64_MOD ==>
     x64_exit_at (elf_install_image f bias elf_checker_relocations value old) bias`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_exit_at] THEN
  SUBGOAL_THEN `W64 (1498486 + bias) = W64 ((1494390 + 4096) + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[X64_LEN_EXIT_TEXT] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_EXIT_SLICES = prove
 (`!m bias.
     x64_exit_at m bias ==>
     x64_bytes_at m (W64 (1498486 + bias)) x64_set_mapped /\
     x64_bytes_at m (W64 (1498493 + bias)) x64_to_region`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_exit_at; x64_exit_text; X64_BYTES_AT_APPEND; X64_W64_SITE_OFFSET] THEN
  REWRITE_TAC[x64_set_mapped; LENGTH_MAP; LENGTH] THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_set_mapped] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_CLOSE_FRESH_SET_MAPPED = prove
 (`!p tail. x64_close_fresh p (APPEND x64_set_mapped tail)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_close_fresh; x64_set_mapped] THEN CONJ_TAC THENL
   [scalar_fresh_tac; scalar_decode_tac]);;

let X64_DECODE_CLOSE_SET_MAPPED = prove
 (`!tail. x64_decode_close (APPEND x64_set_mapped tail) = SOME (XRipByte (W64 1144155) (B8 1), 7)`,
  GEN_TAC THEN REWRITE_TAC[x64_set_mapped; x64_decode_close; MAP; APPEND; U8_B8; BYTE8_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_m) THEN
  REWRITE_TAC[LENGTH] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `4 < SUC (SUC (SUC (SUC (SUC (LENGTH (tail:byte8 list))))))`
    (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[num_CONV `4`; num_CONV `3`; num_CONV `2`; ONE; LT_SUC; LT_0]; ALL_TAC] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REFL_TAC);;

let X64_TO_REGION_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_to_region tail) =
     w64_add (w64_offset p 5) (W64 199)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_to_region; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_m) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_TO_REGION = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_to_region tail) = SOME (XJump [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_to_region; MAP; APPEND] THEN
  step_eval_m [x64_decode_at] THEN
  step_eval_m [x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_m) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 233) (CONS (B8 199) (CONS (B8 0) (CONS (B8 0) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 199)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_to_region; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_TO_REGION_TARGET));
    REWRITE_TAC[]]);;

let X64_STORE1_PUT_BYTE = prove
 (`!m a v. x64_store 1 m a v = put_byte m a (B8 v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ONE; x64_store; x64_byte_at; W64_OFFSET_0]);;

let X64_LOAD1_SOME = prove
 (`!m a b. m a = SOME b ==> x64_load 1 m a = SOME (U8 b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ONE; x64_load] THEN ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES]);;

let X64_MARK_PRESERVES_BYTES_BELOW = prove
 (`!bias m a xs.
     2642696 + bias < WORD64_MOD /\
     a + LENGTH xs <= 2642648 /\
     x64_bytes_at m (W64 (a + bias)) xs ==>
     x64_bytes_at (x64_marked_mem bias m) (W64 (a + bias)) xs`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[X64_BYTES_AT_INDEX] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[x64_marked_mem; x64_mapped_indicator; put_byte; X64_W64_OFFSET_W64] THEN
  SUBGOAL_THEN `~(W64 ((a + bias) + i) = W64 (2642648 + bias))` (fun h -> REWRITE_TAC[h]) THENL
   [DISCH_THEN (fun heq ->
      MP_TAC (AP_TERM `U64` heq) THEN REWRITE_TAC[U64_W64] THEN
      SUBGOAL_THEN `(a + bias) + i < 2642648 + bias` ASSUME_TAC THENL
       [SUBGOAL_THEN `(a + bias) + i = (a + i) + bias` SUBST1_TAC THENL
         [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
          REWRITE_TAC[LT_ADD_RCANCEL] THEN MATCH_MP_TAC LTE_TRANS THEN
          EXISTS_TAC `a + LENGTH (xs:byte8 list)` THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
        ALL_TAC] THEN
      SUBGOAL_THEN `2642648 + bias < WORD64_MOD` ASSUME_TAC THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2642696 + bias` THEN
        ASM_REWRITE_TAC[LT_ADD_RCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
        ALL_TAC] THEN
      SUBGOAL_THEN `(a + bias) + i < WORD64_MOD` ASSUME_TAC THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2642648 + bias` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[MOD_LT] THEN DISCH_THEN (fun heq ->
        MP_TAC (ASSUME `(a + bias) + i < 2642648 + bias`) THEN REWRITE_TAC[heq; LT_REFL]));
    MP_TAC (REWRITE_RULE[X64_BYTES_AT_INDEX] (ASSUME `x64_bytes_at m (W64 (a + bias)) xs`)) THEN
    DISCH_THEN (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[X64_W64_OFFSET_W64]]);;

let X64_MARK_PRESERVES_STACK = prove
 (`!bias m sp i.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     i <= 40 ==>
     x64_load 8 (x64_marked_mem bias m) (W64 (sp + i)) = x64_load 8 m (W64 (sp + i))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_LOAD_EXT THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[x64_marked_mem; x64_mapped_indicator; put_byte; X64_W64_OFFSET_W64] THEN
  SUBGOAL_THEN `~(W64 ((sp + i) + j) = W64 (2642648 + bias))` (fun h -> REWRITE_TAC[h]) THEN
  DISCH_THEN (fun heq ->
    MP_TAC (AP_TERM `U64` heq) THEN REWRITE_TAC[U64_W64] THEN
    SUBGOAL_THEN `2642648 + bias < (sp + i) + j` ASSUME_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
       [REWRITE_TAC[LT_ADD_RCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(sp + i) + j < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 48` THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM ADD_ASSOC; LT_ADD_LCANCEL] THEN
        MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `40 + j` THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[LE_ADD_RCANCEL];
          SUBGOAL_THEN `48 = 40 + 8` SUBST1_TAC THENL
           [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[LT_ADD_LCANCEL]]];
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `2642648 + bias < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `(sp + i) + j` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN DISCH_THEN (fun heq ->
      MP_TAC (ASSUME `2642648 + bias < (sp + i) + j`) THEN REWRITE_TAC[heq; LT_REFL])));;

(* Unified `close` return (`X64MainClose.v`): both `mapped=T` and `mapped=F` converge at `1498697 + bias` *)
let X64_MAIN_CLOSE_RETURN = prove
 (`!mapped bias sp jobs desc size ptr sent stop p.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     x64_close_at_call mapped bias sp jobs desc size ptr sent /\
     x64_close_frame bias sp sent stop p /\
     (mapped ==> x64_exit_at (x64_dmem sent) bias /\ (?x. x64_dmem stop (x64_mapped_indicator bias) = SOME x)) ==>
     x64_terminates x64_close_step
       (\u. x64_pc u = W64 (1498697 + bias) /\
            x64_input_ready sp jobs size ptr (x64_machine u) /\
            x64_dmem (x64_machine u) = x64_close_result_mem mapped bias (x64_dmem stop) /\
            (mapped ==> x64_dmem (x64_machine u) (x64_mapped_indicator bias) = SOME (B8 1)))
       (MK_x64_state stop p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_close_at_call; x64_close_frame] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
      (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC)))) THEN
  SUBGOAL_THEN `2642696 + bias < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN ASM_REWRITE_TAC[LE_ADD]];
    ALL_TAC] THEN
  (* Step 1: RET from close@PLT -> returnSite mapped + bias *)
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\u. u = MK_x64_state (x64_ret_data stop) (W64 (x64_close_return_site mapped + bias)) /\
                  x64_call_sp (x64_ret_data stop) = W64 sp /\
                  x64_regs (x64_ret_data stop) RSP = W64 (sp + 8) /\
                  x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (x64_close_return_site mapped + bias)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_CLOSE_TERMINATES_LIFT_MAP THEN MATCH_MP_TAC X64_MAP_TERMINATES_LIFT_ARGV THEN
    MATCH_MP_TAC X64_ARGV_TERMINATES_LIFT_TEST THEN
    MATCH_MP_TAC (SPECL [`bias:num`; `sent:x64_data`; `stop:x64_data`; `p:word64`;
                         `W64 (x64_close_return_site mapped + bias)`] X64_POPPED_RET) THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG] THEN
    MP_TAC (REWRITE_RULE[x64_ret_frame] (ASSUME `x64_ret_frame bias sent stop p`)) THEN
    DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))) THEN
    ASM_REWRITE_TAC[W64_ADD_W64];
    ALL_TAC] THEN
  X_GEN_TAC `u0:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  DISJ_CASES_THEN SUBST_ALL_TAC (SPEC `mapped:bool` BOOL_CASES_AX) THEN
  REWRITE_TAC[x64_close_return_site; x64_close_result_mem] THENL
   [(* mapped = T: write BSS flag at 2642648+bias := 1, then JMP +199 -> 1498697+bias *)
    MP_TAC (ASSUME `T ==> x64_exit_at (x64_dmem sent) bias /\ (?x. x64_dmem stop (x64_mapped_indicator bias) = SOME x)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `xold:byte8` ASSUME_TAC)) THEN
    SUBGOAL_THEN `x64_exit_at (x64_dmem stop) bias` ASSUME_TAC THENL
     [REWRITE_TAC[x64_exit_at] THEN
      MATCH_MP_TAC (SPECL [`bias:num`; `sent:x64_data`; `stop:x64_data`; `p:word64`] X64_RET_FRAME_PRESERVES_BELOW) THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MP_TAC (ASSUME `x64_exit_at (x64_dmem sent) bias`) THEN REWRITE_TAC[x64_exit_at];
        REWRITE_TAC[X64_LEN_EXIT_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    MP_TAC (MATCH_MP X64_EXIT_SLICES (ASSUME `x64_exit_at (x64_dmem stop) bias`)) THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    (* Step 2: MOV BYTE PTR [RIP+1144155], 1 *)
    MATCH_MP_TAC X64_CLOSE_ACTION_STEP THEN
    MAP_EVERY EXISTS_TAC [`1498493`; `x64_set_mapped`; `XRipByte (W64 1144155) (B8 1)`; `7`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x64_set_mapped; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
      CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[X64_CLOSE_FRESH_SET_MAPPED];
      REWRITE_TAC[X64_DECODE_CLOSE_SET_MAPPED];
      REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[x64_run_close_all; x64_write_mem_all; W64_ADD_W64] THEN
    SUBGOAL_THEN `(1498493 + bias) + 1144155 = 2642648 + bias` SUBST1_TAC THENL
     [SUBGOAL_THEN `(1498493 + bias) + 1144155 = (1498493 + 1144155) + bias` SUBST1_TAC THENL
       [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
        AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM x64_mapped_indicator] THEN
    SUBGOAL_THEN `x64_load 1 (x64_dmem (x64_ret_data stop)) (x64_mapped_indicator bias) = SOME (U8 xold)`
      SUBST1_TAC THENL
     [MATCH_MP_TAC X64_LOAD1_SOME THEN REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_STORE1_PUT_BYTE; U64_W64; U8_B8; BYTE8_MOD; WORD64_MOD] THEN
    CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    SUBGOAL_THEN `x64_dmem (x64_ret_data stop) = x64_dmem stop` SUBST1_TAC THENL
     [REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG]; ALL_TAC] THEN
    REWRITE_TAC[GSYM x64_marked_mem] THEN
    ABBREV_TAC `dm = x64_set_mem (x64_ret_data stop) (x64_marked_mem bias (x64_dmem stop))` THEN
    (* Step 3: JMP +199 -> 1498697 + bias *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CLOSE_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_CLOSE_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
    SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem dm) (W64 (1498493 + bias)) 15 = APPEND x64_to_region r3`
      (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [EXPAND_TAC "dm" THEN REWRITE_TAC[X64_DMEM_SET_MEM] THEN
        MATCH_MP_TAC X64_MARK_PRESERVES_BYTES_BELOW THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        REWRITE_TAC[x64_to_region; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[x64_to_region; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_TO_REGION; X64_TO_REGION_TARGET; x64_interp_all;
                    X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    SUBGOAL_THEN `1498493 + 5 = 1498498` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `(1498498 + bias) + 199 = 1498697 + bias` SUBST1_TAC THENL
     [SUBGOAL_THEN `(1498498 + bias) + 199 = (1498498 + 199) + bias` SUBST1_TAC THENL
       [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
        AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    MATCH_MP_TAC X64_TERMINATES_BASE THEN BETA_TAC THEN
    EXPAND_TAC "dm" THEN
    REWRITE_TAC[x64_pc; x64_machine; x64_input_ready; x64_call_sp;
                X64_REGS_SET_MEM; X64_DMEM_SET_MEM] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG; distinctness "reg16"] THEN
    REPEAT CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `x64_load 8 (x64_dmem stop) (W64 (sp + 40))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC X64_MARK_PRESERVES_STACK THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        CONV_TAC NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[]];
      EXISTS_TAC `U64 (W64 (1498486 + bias))` THEN
      SUBGOAL_THEN `W64 sp = W64 (sp + 0)` SUBST1_TAC THENL [REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `x64_load 8 (x64_dmem stop) (W64 (sp + 0))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC X64_MARK_PRESERVES_STACK THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[ADD_CLAUSES] THEN
        MP_TAC (ASSUME `x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (x64_close_return_site T + bias)))`) THEN
        REWRITE_TAC[x64_close_return_site]];
      REWRITE_TAC[x64_marked_mem; put_byte]];
    (* mapped = F: RET already landed at 1498697 + bias! *)
    MATCH_MP_TAC X64_TERMINATES_BASE THEN BETA_TAC THEN
    ASM_REWRITE_TAC[x64_pc; x64_machine; x64_input_ready] THEN
    ASM_REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG; X64_DMEM_SET_REG; distinctness "reg16";
                    x64_close_return_site] THEN
    EXISTS_TAC `U64 (W64 (1498697 + bias))` THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_numeric_main_map_close_theorems =
 [ "X64_RUN_SCALAR_ALL_MONO", X64_RUN_SCALAR_ALL_MONO;
   "X64_MAP_STEP_MONO", X64_MAP_STEP_MONO;
   "X64_MAP_STEP_LIFT_ARGV", X64_MAP_STEP_LIFT_ARGV;
   "X64_MAP_STEP_LIFT_OUTPUT", X64_MAP_STEP_LIFT_OUTPUT;
   "X64_MAP_TERMINATES_LIFT_ARGV", X64_MAP_TERMINATES_LIFT_ARGV;
   "X64_MAP_SCALAR_STEP", X64_MAP_SCALAR_STEP;
   "X64_BIT_OP_AND_LE_L", X64_BIT_OP_AND_LE_L;
   "X64_PUT_LOW_LO_BYTE", X64_PUT_LOW_LO_BYTE;
   "X64_SET_COND_LO_BYTE", X64_SET_COND_LO_BYTE;
   "X64_MODE_FLAG", X64_MODE_FLAG;
   "X64_POSITIVE_TEST", X64_POSITIVE_TEST;
   "X64_SIZE_FLAG", X64_SIZE_FLAG;
   "X64_COMBINED_FLAG", X64_COMBINED_FLAG;
   "X64_MAP_FLAGS_CLASSIFIED", X64_MAP_FLAGS_CLASSIFIED;
   "X64_LEN_MAP_TEXT", X64_LEN_MAP_TEXT;
   "X64_ELF_EMBEDDED_MAP_TEXT", X64_ELF_EMBEDDED_MAP_TEXT;
   "X64_MAP_SLICES", X64_MAP_SLICES;
   "X64_DECODE_NUM_FILE_MASK_NONE", X64_DECODE_NUM_FILE_MASK_NONE;
   "X64_DECODE_EXTRA_FILE_MASK", X64_DECODE_EXTRA_FILE_MASK;
   "X64_FRESH_LOAD_MODE", X64_FRESH_LOAD_MODE;
   "X64_DECODE_SCALAR_LOAD_MODE", X64_DECODE_SCALAR_LOAD_MODE;
   "X64_FRESH_CMP_FILE", X64_FRESH_CMP_FILE;
   "X64_DECODE_SCALAR_CMP_FILE", X64_DECODE_SCALAR_CMP_FILE;
   "X64_FRESH_SAVE_REGULAR", X64_FRESH_SAVE_REGULAR;
   "X64_DECODE_SCALAR_SAVE_REGULAR", X64_DECODE_SCALAR_SAVE_REGULAR;
   "X64_DECODE_LOAD_SIZE", X64_DECODE_LOAD_SIZE;
   "X64_FRESH_TEST_SIZE", X64_FRESH_TEST_SIZE;
   "X64_DECODE_SCALAR_TEST_SIZE", X64_DECODE_SCALAR_TEST_SIZE;
   "X64_FRESH_SAVE_POSITIVE", X64_FRESH_SAVE_POSITIVE;
   "X64_DECODE_SCALAR_SAVE_POSITIVE", X64_DECODE_SCALAR_SAVE_POSITIVE;
   "X64_FRESH_COMBINE_BITS", X64_FRESH_COMBINE_BITS;
   "X64_DECODE_SCALAR_COMBINE_BITS", X64_DECODE_SCALAR_COMBINE_BITS;
   "X64_FRESH_REQUIRE_ONE", X64_FRESH_REQUIRE_ONE;
   "X64_DECODE_SCALAR_REQUIRE_ONE", X64_DECODE_SCALAR_REQUIRE_ONE;
   "X64_TO_FALLBACK_TARGET", X64_TO_FALLBACK_TARGET;
   "X64_DECODE_TO_FALLBACK", X64_DECODE_TO_FALLBACK;
   "X64_DECODE_NUM_NO_ADDRESS_NONE", X64_DECODE_NUM_NO_ADDRESS_NONE;
   "X64_DECODE_EXTRA_NO_ADDRESS", X64_DECODE_EXTRA_NO_ADDRESS;
   "X64_DECODE_LENGTH_ARG", X64_DECODE_LENGTH_ARG;
   "X64_DECODE_NUM_PROT_READ_NONE", X64_DECODE_NUM_PROT_READ_NONE;
   "X64_DECODE_EXTRA_PROT_READ", X64_DECODE_EXTRA_PROT_READ;
   "X64_DECODE_NUM_MAP_PRIVATE_NONE", X64_DECODE_NUM_MAP_PRIVATE_NONE;
   "X64_DECODE_EXTRA_MAP_PRIVATE", X64_DECODE_EXTRA_MAP_PRIVATE;
   "X64_DECODE_MAP_FD", X64_DECODE_MAP_FD;
   "X64_FRESH_NO_OFFSET", X64_FRESH_NO_OFFSET;
   "X64_DECODE_SCALAR_NO_OFFSET", X64_DECODE_SCALAR_NO_OFFSET;
   "X64_MAP_CALL_TARGET", X64_MAP_CALL_TARGET;
   "X64_DECODE_MAP_CALL", X64_DECODE_MAP_CALL;
   "X64_LOAD4_LT", X64_LOAD4_LT;
   "X64_MOV32_REG_EBP", X64_MOV32_REG_EBP;
   "X64_MAIN_MAP_GUARD", X64_MAIN_MAP_GUARD;
   "X64_MAIN_MAP_CALL", X64_MAIN_MAP_CALL;
   "X64_MAIN_MAP_ROUTE", X64_MAIN_MAP_ROUTE;
   "X64_LEN_CLOSE_TEXT", X64_LEN_CLOSE_TEXT;
   "X64_ELF_EMBEDDED_CLOSE_TEXT", X64_ELF_EMBEDDED_CLOSE_TEXT;
   "X64_CLOSE_SLICES", X64_CLOSE_SLICES;
   "X64_DECODE_CMP_FAILED", X64_DECODE_CMP_FAILED;
   "X64_JUMP_FAILED_TARGET", X64_JUMP_FAILED_TARGET;
   "X64_DECODE_JUMP_FAILED", X64_DECODE_JUMP_FAILED;
   "X64_DECODE_SAVE_MAPPING", X64_DECODE_SAVE_MAPPING;
   "X64_DECODE_COPY_DESCRIPTOR", X64_DECODE_COPY_DESCRIPTOR;
   "X64_CLOSE_CALL_TARGET", X64_CLOSE_CALL_TARGET;
   "X64_DECODE_CLOSE_CALL", X64_DECODE_CLOSE_CALL;
   "X64_CMP_EQUAL_W64", X64_CMP_EQUAL_W64;
   "X64_MAIN_MAP_RESULT_BRANCH", X64_MAIN_MAP_RESULT_BRANCH;
   "X64_MAIN_CLOSE_CALL", X64_MAIN_CLOSE_CALL;
   "X64_MAIN_MAP_RETURN", X64_MAIN_MAP_RETURN;
   "X64_RUN_CLOSE_ALL_MONO", X64_RUN_CLOSE_ALL_MONO;
   "X64_CLOSE_STEP_MONO", X64_CLOSE_STEP_MONO;
   "X64_CLOSE_STEP_LIFT_MAP", X64_CLOSE_STEP_LIFT_MAP;
   "X64_CLOSE_STEP_LIFT_OUTPUT", X64_CLOSE_STEP_LIFT_OUTPUT;
   "X64_CLOSE_TERMINATES_LIFT_MAP", X64_CLOSE_TERMINATES_LIFT_MAP;
   "X64_CLOSE_ACTION_STEP", X64_CLOSE_ACTION_STEP;
   "X64_LEN_EXIT_TEXT", X64_LEN_EXIT_TEXT;
   "X64_ELF_EMBEDDED_EXIT_TEXT", X64_ELF_EMBEDDED_EXIT_TEXT;
   "X64_EXIT_SLICES", X64_EXIT_SLICES;
   "X64_CLOSE_FRESH_SET_MAPPED", X64_CLOSE_FRESH_SET_MAPPED;
   "X64_DECODE_CLOSE_SET_MAPPED", X64_DECODE_CLOSE_SET_MAPPED;
   "X64_TO_REGION_TARGET", X64_TO_REGION_TARGET;
   "X64_DECODE_TO_REGION", X64_DECODE_TO_REGION;
   "X64_STORE1_PUT_BYTE", X64_STORE1_PUT_BYTE;
   "X64_LOAD1_SOME", X64_LOAD1_SOME;
   "X64_MARK_PRESERVES_BYTES_BELOW", X64_MARK_PRESERVES_BYTES_BELOW;
   "X64_MARK_PRESERVES_STACK", X64_MARK_PRESERVES_STACK;
   "X64_MAIN_CLOSE_RETURN", X64_MAIN_CLOSE_RETURN ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 numeric main map/close theorem: " ^ name);
      Printf.printf "[X64 NUMERIC MAIN MAP CLOSE VERIFIED] %s\n%!" name)
    x64_numeric_main_map_close_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_numeric_main_map_close";;
