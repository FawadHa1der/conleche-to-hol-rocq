(* ========================================================================= *)
(* x64_numeric_main_prologue.ml: Faithful HOL Light port of                  *)
(* `X64MainPrologue.v`, `X64MainReturnFrame.v`, and `X64MainArgv.v` over     *)
(* genuine fixed-width `word64`/`byte8` and the concrete label-free          *)
(* `x64_numeric_step` / `x64_output_step` x86-64 byte machine.               *)
(*                                                                           *)
(* Proves:                                                                   *)
(*   - Part 1 (`X64MainPrologue.v`): exact 17-byte `main` prologue           *)
(*     (`PUSH RBP/R15/R14/R13/R12/RBX`; `SUB RSP, 328`) at file offset       *)
(*     1494160 / VA `1498256 + bias` -> `setupPC = 1498273 + bias`,          *)
(*     concrete byte decoding for all 7 instructions, single-step `PUSH`     *)
(*     and `SUB RSP, 328` numeric execution, ELF64 relocation preservation   *)
(*     (`X64_ELF_EMBEDDED_MAIN_PROLOGUE`), and 7-step concrete execution     *)
(*     (`X64_NUMERIC_MAIN_PROLOGUE_EXEC`) storing the exact 6 callee-save    *)
(*     words at `sp+336..sp+376` (matching `X64_NUMERIC_MAIN_TAIL_EXEC`),    *)
(*     preserving caller return address at `sp+384` and all outside memory.  *)
(*   - Part 2 (`X64MainReturnFrame.v`): caller return word protection        *)
(*     (`x64_higher_mem`, `X64_HIGHER_LOADED`, `X64_RETAINED_RETURN`,        *)
(*     `X64_STORE_BELOW_RETURN`, `X64_RESTORE_RETURN`).                      *)
(*   - Part 3 (`X64MainArgv.v`): exact 38-byte `argc`/`argv` check &         *)
(*     `CALL strncmp@PLT` at file offset 1494177 / VA `1498273 + bias`       *)
(*     plus 8-byte `"--jobs=\0"` literal at `3764 + bias`, all concrete      *)
(*     byte decodings, signed 32-bit `argc < 2` flag equivalence             *)
(*     (`X64_SIGNED_ARGC_LT_2`), 3-step `X64_MAIN_ARGC_BRANCH`, 6-step       *)
(*     `X64_MAIN_COMPARE_CALL`, 9-step `X64_MAIN_ARGV_REQUEST`, and the      *)
(*     16-step end-to-end `main` entry capstone `X64_MAIN_ENTRY_TO_STRNCMP`. *)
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

let step_eval_p = X64_numeric_output_tagged.step_eval_t;;
let tail_decode_eval_p = X64_numeric_output_tagged.tail_decode_eval_t;;
let extra_eval_p = X64_numeric_output_tagged.extra_eval_t;;
let unsigned_le_conv_p = X64_numeric_output_tagged.unsigned_le_conv_t;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Concrete 17-Byte `X64MainPrologue` & 7-Step Numeric Execution     *)
(* ------------------------------------------------------------------------- *)
let x64_push_rbp = new_definition `x64_push_rbp : byte8 list = [B8 85]`;;
let x64_push_r15 = new_definition `x64_push_r15 : byte8 list = MAP B8 [65; 87]`;;
let x64_push_r14 = new_definition `x64_push_r14 : byte8 list = MAP B8 [65; 86]`;;
let x64_push_r13 = new_definition `x64_push_r13 : byte8 list = MAP B8 [65; 85]`;;
let x64_push_r12 = new_definition `x64_push_r12 : byte8 list = MAP B8 [65; 84]`;;
let x64_push_rbx = new_definition `x64_push_rbx : byte8 list = [B8 83]`;;
let x64_reserve_frame = new_definition
 `x64_reserve_frame : byte8 list = MAP B8 [72; 129; 236; 72; 1; 0; 0]`;;

let x64_main_prologue = new_definition
 `x64_main_prologue : byte8 list =
    APPEND x64_push_rbp
      (APPEND x64_push_r15
        (APPEND x64_push_r14
          (APPEND x64_push_r13
            (APPEND x64_push_r12
              (APPEND x64_push_rbx x64_reserve_frame)))))`;;

let x64_main_pc = new_definition `x64_main_pc (bias:num) : word64 = W64 (1498256 + bias)`;;
let x64_setup_pc = new_definition `x64_setup_pc (bias:num) : word64 = W64 (1498273 + bias)`;;

let x64_reserved_data = new_definition
 `x64_reserved_data (d:x64_data) =
    let b = x64_regs d RSP in
    let a = W64 328 in
    let v = w64_sub b a in
    x64_set_reg (x64_set_flags d (x64_sub_flags b a v)) RSP v`;;

let x64_outside_saves = new_definition
 `x64_outside_saves (sp:num) (q:word64) <=>
    !n. sp + 336 <= n /\ n < sp + 384 ==> ~(q = W64 n)`;;

let x64_retained_saves = new_definition
 `x64_retained_saves (sp:num) (old:word64->byte8 option) (now:word64->byte8 option) <=>
    !q. x64_outside_saves sp q ==> now q = old q`;;

let x64_incoming_return = new_definition
 `x64_incoming_return (sp:num) (m:word64->byte8 option) (target:word64) <=>
    x64_load 8 m (W64 (sp + 384)) = SOME (U64 target)`;;

let x64_saves_writable = new_definition
 `x64_saves_writable (m:word64->byte8 option) (sp:num) <=>
    !x. sp + 336 <= x /\ x < sp + 384 ==> x64_owned m (W64 x)`;;

let X64_LEN_PUSH_RBP = prove
 (`LENGTH x64_push_rbp = 1`,
  REWRITE_TAC[x64_push_rbp; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
let X64_LEN_PUSH_R15 = prove
 (`LENGTH x64_push_r15 = 2`,
  REWRITE_TAC[x64_push_r15; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
let X64_LEN_PUSH_R14 = prove
 (`LENGTH x64_push_r14 = 2`,
  REWRITE_TAC[x64_push_r14; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
let X64_LEN_PUSH_R13 = prove
 (`LENGTH x64_push_r13 = 2`,
  REWRITE_TAC[x64_push_r13; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
let X64_LEN_PUSH_R12 = prove
 (`LENGTH x64_push_r12 = 2`,
  REWRITE_TAC[x64_push_r12; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
let X64_LEN_PUSH_RBX = prove
 (`LENGTH x64_push_rbx = 1`,
  REWRITE_TAC[x64_push_rbx; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
let X64_LEN_RESERVE_FRAME = prove
 (`LENGTH x64_reserve_frame = 7`,
  REWRITE_TAC[x64_reserve_frame; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_LEN_MAIN_PROLOGUE = prove
 (`LENGTH x64_main_prologue = 17`,
  REWRITE_TAC[x64_main_prologue; LENGTH_APPEND; X64_LEN_PUSH_RBP; X64_LEN_PUSH_R15;
              X64_LEN_PUSH_R14; X64_LEN_PUSH_R13; X64_LEN_PUSH_R12; X64_LEN_PUSH_RBX;
              X64_LEN_RESERVE_FRAME] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_DECODE_PUSH_RBP = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_push_rbp tail) = SOME (XPush (XRM (XReg RBP)), 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_push_rbp] THEN tail_decode_eval_p);;

let X64_DECODE_PUSH_R15 = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_push_r15 tail) = SOME (XPush (XRM (XReg R15)), 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_push_r15] THEN tail_decode_eval_p);;

let X64_DECODE_PUSH_R14 = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_push_r14 tail) = SOME (XPush (XRM (XReg R14)), 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_push_r14] THEN tail_decode_eval_p);;

let X64_DECODE_PUSH_R13 = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_push_r13 tail) = SOME (XPush (XRM (XReg R13)), 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_push_r13] THEN tail_decode_eval_p);;

let X64_DECODE_PUSH_R12 = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_push_r12 tail) = SOME (XPush (XRM (XReg R12)), 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_push_r12] THEN tail_decode_eval_p);;

let X64_DECODE_PUSH_RBX = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_push_rbx tail) = SOME (XPush (XRM (XReg RBX)), 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_push_rbx] THEN tail_decode_eval_p);;

let X64_DECODE_RESERVE_FRAME = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_reserve_frame tail) =
     SOME (XBin XSub (XReg RSP) (XImm (W64 328)), 7)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_reserve_frame] THEN tail_decode_eval_p);;

let X64_W64_SUB_ADD_CANCEL = prove
 (`!k d. d < WORD64_MOD ==> w64_sub (W64 (k + d)) (W64 d) = W64 k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[w64_sub; W64_EQ_IFF; U64_W64] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM MOD_ADD_MOD] THEN
  REWRITE_TAC[MOD_MOD_REFL] THEN
  SUBGOAL_THEN `((k + d) MOD WORD64_MOD + (WORD64_MOD - d) MOD WORD64_MOD) MOD WORD64_MOD =
                ((k + d) + (WORD64_MOD - d)) MOD WORD64_MOD` SUBST1_TAC THENL
   [REWRITE_TAC[MOD_ADD_MOD]; ALL_TAC] THEN
  SUBGOAL_THEN `(k + d) + (WORD64_MOD - d) = WORD64_MOD + k` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN
    SUBGOAL_THEN `d + (WORD64_MOD - d) = WORD64_MOD` SUBST1_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN MATCH_MP_TAC SUB_ADD THEN
      MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_ACCEPT_TAC ADD_SYM];
    REWRITE_TAC[MOD_ADD_SELF_L]]);;

let X64_W64_SUB_328 = prove
 (`!sp. w64_sub (W64 (sp + 336)) (W64 328) = W64 (sp + 8)`,
  GEN_TAC THEN
  SUBGOAL_THEN `sp + 336 = (sp + 8) + 328` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_W64_SUB_ADD_CANCEL THEN
    REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_STORE_PRESERVES_LOAD8_ABOVE = prove
 (`!m k pos v.
     k + 8 <= pos /\ pos + 8 < WORD64_MOD ==>
     x64_load 8 (x64_store 8 m (W64 k) v) (W64 pos) = x64_load 8 m (W64 pos)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_LOAD_STORE_DISJOINT THEN
  X_GEN_TAC `i:num` THEN X_GEN_TAC `j:num` THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN (fun heq ->
    MP_TAC (AP_TERM `U64` heq) THEN REWRITE_TAC[X64_W64_OFFSET_W64; U64_W64] THEN
    SUBGOAL_THEN `pos + i < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `pos + 8` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL];
      ALL_TAC] THEN
    SUBGOAL_THEN `k + j < pos` ASSUME_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `k + 8` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL];
      ALL_TAC] THEN
    SUBGOAL_THEN `k + j < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `pos:num` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `pos + 8` THEN
        ASM_REWRITE_TAC[LE_ADD]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `k + j < pos + i` MP_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `pos:num` THEN
      ASM_REWRITE_TAC[LE_ADD];
      ASM_REWRITE_TAC[LT_REFL]]));;

let X64_STORE_PRESERVES_RETAINED_SAVES = prove
 (`!sp old m k v.
     sp + 336 <= k /\ k + 8 <= sp + 384 /\ x64_retained_saves sp old m ==>
     x64_retained_saves sp old (x64_store 8 m (W64 k) v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_retained_saves; x64_outside_saves] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  X_GEN_TAC `q:word64` THEN DISCH_TAC THEN
  SUBGOAL_THEN `x64_store 8 m (W64 k) v q = m q` SUBST1_TAC THENL
   [MATCH_MP_TAC X64_STORE_OUTSIDE THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[X64_W64_OFFSET_W64] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[LE_ADD];
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `k + 8` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_STORE_PRESERVES_SAVES_WRITABLE = prove
 (`!m sp k v.
     x64_saves_writable m sp ==>
     x64_saves_writable (x64_store 8 m (W64 k) v) sp`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_saves_writable; x64_owned] THEN
  DISCH_TAC THEN X_GEN_TAC `x:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `old:byte8` ASSUME_TAC) THEN
  MATCH_MP_TAC X64_STORE_PRESERVES_OWNED THEN
  EXISTS_TAC `old:byte8` THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_DMEM_SET_MEM = prove
 (`!d m. x64_dmem (x64_set_mem d m) = m`,
  REWRITE_TAC[x64_set_mem; x64_dmem]);;

let X64_REGS_SET_MEM = prove
 (`!d m r. x64_regs (x64_set_mem d m) r = x64_regs d r`,
  REWRITE_TAC[x64_set_mem; x64_regs]);;

let X64_NUMERIC_PUSH_STEP = prove
 (`!p d xs r k P.
     (!tail. x64_numeric_decode p (APPEND xs tail) = SOME (XPush (XRM (XReg r)), LENGTH xs)) /\
     x64_bytes_at (x64_dmem d) p xs /\
     LENGTH xs <= 15 /\
     x64_regs d RSP = W64 (k + 8) /\
     (!i. i < 8 ==> x64_owned (x64_dmem d) (W64 (k + i))) /\
     P (MK_x64_state
          (x64_set_reg
             (x64_set_mem d (x64_store 8 (x64_dmem d) (W64 k) (U64 (x64_regs d r))))
             RSP (W64 k))
          (w64_offset p (LENGTH xs))) ==>
     x64_numeric_step x64_numeric_decode x64_numeric_target P (MK_x64_state d p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?rest. x64_current_bytes (x64_dmem d) p 15 = APPEND xs rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?old. x64_load 8 (x64_dmem d) (W64 k) = SOME old`
    (X_CHOOSE_THEN `old:num` ASSUME_TAC) THENL
   [REWRITE_TAC[X64_LOAD_OWNED; X64_W64_OFFSET_W64] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[x64_interp_all; x64_read_op_all; X64_READ_REG64; x64_write_mem_all;
                  X64_W64_SUB_8; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[]);;

let X64_NUMERIC_RESERVE_STEP = prove
 (`!p d P.
     x64_bytes_at (x64_dmem d) p x64_reserve_frame /\
     P (MK_x64_state (x64_reserved_data d) (w64_offset p 7)) ==>
     x64_numeric_step x64_numeric_decode x64_numeric_target P (MK_x64_state d p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?rest. x64_current_bytes (x64_dmem d) p 15 = APPEND x64_reserve_frame rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[X64_LEN_RESERVE_FRAME] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_RESERVE_FRAME; x64_interp_all; x64_read_op_all;
                  X64_READ_REG64; X64_WRITE_REG64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  UNDISCH_TAC `(P:x64_state->bool) (MK_x64_state (x64_reserved_data d) (w64_offset p 7))` THEN
  REWRITE_TAC[x64_reserved_data; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN DISCH_THEN ACCEPT_TAC);;

(* Helper: one push step preserves bytes of remaining prologue below sp *)
let X64_PROLOGUE_PUSH_PRESERVES_BYTES = prove
 (`!m base_va xs bias sp k v.
     x64_bytes_at m (W64 (base_va + bias)) xs /\
     base_va + LENGTH xs <= 2642696 /\
     2642696 + bias <= sp /\
     sp + 336 <= k /\
     k + 8 <= sp + 384 /\
     sp + 392 < WORD64_MOD ==>
     x64_bytes_at (x64_store 8 m (W64 k) v) (W64 (base_va + bias)) xs`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp + 336` THEN
      ASM_REWRITE_TAC[LE_ADD]];
    MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 384` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV]]);;

(* Helper: 8 bytes at k inside [sp+336, sp+384) are writable given x64_saves_writable *)
let X64_SAVES_WRITABLE_SLOT = prove
 (`!m sp k i.
     x64_saves_writable m sp /\ sp + 336 <= k /\ k + 8 <= sp + 384 /\ i < 8 ==>
     x64_owned m (W64 (k + i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_saves_writable] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[LE_ADD];
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `k + 8` THEN
    ASM_REWRITE_TAC[LT_ADD_LCANCEL]]);;

(* 7-step concrete byte execution of `main`'s prologue:
   `mainPC = 1498256 + bias` -> `setupPC = 1498273 + bias`,
   storing all 6 callee-saved words at `sp+336..sp+376` matching `X64_NUMERIC_MAIN_TAIL_EXEC`! *)
let X64_NUMERIC_MAIN_PROLOGUE_EXEC = prove
 (`!bias sp target d Q.
     2642696 + bias <= sp /\
     sp + 392 < WORD64_MOD /\
     x64_regs d RSP = W64 (sp + 384) /\
     x64_incoming_return sp (x64_dmem d) target /\
     x64_saves_writable (x64_dmem d) sp /\
     x64_bytes_at (x64_dmem d) (x64_main_pc bias) x64_main_prologue /\
     (!after.
        x64_regs after RSP = W64 (sp + 8) /\
        (!r. ~(r = RSP) ==> x64_regs after r = x64_regs d r) /\
        x64_load 8 (x64_dmem after) (W64 (sp + 336)) = SOME (U64 (x64_regs d RBX)) /\
        x64_load 8 (x64_dmem after) (W64 (sp + 344)) = SOME (U64 (x64_regs d R12)) /\
        x64_load 8 (x64_dmem after) (W64 (sp + 352)) = SOME (U64 (x64_regs d R13)) /\
        x64_load 8 (x64_dmem after) (W64 (sp + 360)) = SOME (U64 (x64_regs d R14)) /\
        x64_load 8 (x64_dmem after) (W64 (sp + 368)) = SOME (U64 (x64_regs d R15)) /\
        x64_load 8 (x64_dmem after) (W64 (sp + 376)) = SOME (U64 (x64_regs d RBP)) /\
        x64_incoming_return sp (x64_dmem after) target /\
        x64_retained_saves sp (x64_dmem d) (x64_dmem after) ==>
        Q (MK_x64_state after (x64_setup_pc bias))) ==>
     x64_terminates (x64_numeric_step x64_numeric_decode x64_numeric_target) Q
       (MK_x64_state d (x64_main_pc bias))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Split the 17-byte prologue into its 7 instruction slices *)
  MP_TAC (REWRITE_RULE[x64_main_pc; x64_main_prologue; X64_BYTES_AT_APPEND; X64_W64_SITE_OFFSET;
                       X64_LEN_PUSH_RBP; X64_LEN_PUSH_R15; X64_LEN_PUSH_R14; X64_LEN_PUSH_R13;
                       X64_LEN_PUSH_R12; X64_LEN_PUSH_RBX]
    (ASSUME `x64_bytes_at (x64_dmem d) (x64_main_pc bias) x64_main_prologue`)) THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `x64_retained_saves sp (x64_dmem d) (x64_dmem d)` ASSUME_TAC THENL
   [REWRITE_TAC[x64_retained_saves]; ALL_TAC] THEN
  (* Helper tactic for slot arithmetic: sp + a <= sp + b and (sp + a) + 8 = sp + (a + 8) *)
  let slot_bounds_tac =
    REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV in
  let slot_top_lt_tac =
    MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 392` THEN CONJ_TAC THENL
     [slot_bounds_tac; FIRST_ASSUM ACCEPT_TAC] in
  (* Prove once that x64_retained_saves preserves ANY bytes_at below 2642696 *)
  SUBGOAL_THEN
    `!m base_va xs.
       x64_retained_saves sp (x64_dmem d) m /\
       x64_bytes_at (x64_dmem d) (W64 (base_va + bias)) xs /\
       base_va + LENGTH xs <= 2642696 ==>
       x64_bytes_at m (W64 (base_va + bias)) xs`
    (ASSUME_TAC) THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[x64_retained_saves; x64_outside_saves; X64_BYTES_AT_INDEX] THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    X_GEN_TAC `ci:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `m (w64_offset (W64 (base_va + bias)) ci) = x64_dmem d (w64_offset (W64 (base_va + bias)) ci)`
      SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `sn:num` THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      DISCH_THEN (fun heq ->
        MP_TAC (AP_TERM `U64` heq) THEN REWRITE_TAC[X64_W64_OFFSET_W64; U64_W64] THEN
        SUBGOAL_THEN `(base_va + bias) + ci < sp` ASSUME_TAC THENL
         [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
           [SUBGOAL_THEN `(base_va + bias) + ci = (base_va + ci) + bias` SUBST1_TAC THENL
             [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
              REWRITE_TAC[LT_ADD_RCANCEL] THEN MATCH_MP_TAC LTE_TRANS THEN
              EXISTS_TAC `base_va + LENGTH (xs:byte8 list)` THEN
              ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
            FIRST_ASSUM ACCEPT_TAC];
          ALL_TAC] THEN
        SUBGOAL_THEN `(base_va + bias) + ci < WORD64_MOD` ASSUME_TAC THENL
         [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 392` THEN ASM_REWRITE_TAC[LE_ADD]];
          ALL_TAC] THEN
        SUBGOAL_THEN `sn < WORD64_MOD` ASSUME_TAC THENL
         [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 384` THEN CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN
            ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
          ALL_TAC] THEN
        ASM_SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
        SUBGOAL_THEN `(base_va + bias) + ci < sn` MP_TAC THENL
         [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp + 336` THEN ASM_REWRITE_TAC[LE_ADD]];
          ASM_REWRITE_TAC[LT_REFL]]);
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  let use_retained_code_tac len_thm =
    FIRST_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[len_thm] THEN CONV_TAC NUM_REDUCE_CONV] in
  (* Step 1: PUSH RBP -> sp + 376 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_NUMERIC_STEP_MONO; ALL_TAC] THEN
  REWRITE_TAC[x64_main_pc] THEN
  MATCH_MP_TAC X64_NUMERIC_PUSH_STEP THEN
  MAP_EVERY EXISTS_TAC [`x64_push_rbp`; `RBP`; `sp + 376`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[X64_LEN_PUSH_RBP; X64_DECODE_PUSH_RBP];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[X64_LEN_PUSH_RBP] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC X64_SAVES_WRITABLE_SLOT THEN EXISTS_TAC `sp:num` THEN
    REPEAT CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; slot_bounds_tac; slot_bounds_tac; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[X64_LEN_PUSH_RBP; X64_W64_SITE_OFFSET] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ABBREV_TAC `m1 = x64_store 8 (x64_dmem d) (W64 (sp + 376)) (U64 (x64_regs d RBP))` THEN
  ABBREV_TAC `d1 = x64_set_reg (x64_set_mem d m1) RSP (W64 (sp + 376))` THEN
  SUBGOAL_THEN `x64_saves_writable m1 sp` ASSUME_TAC THENL
   [EXPAND_TAC "m1" THEN MATCH_MP_TAC X64_STORE_PRESERVES_SAVES_WRITABLE THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_retained_saves sp (x64_dmem d) m1` ASSUME_TAC THENL
   [EXPAND_TAC "m1" THEN MATCH_MP_TAC X64_STORE_PRESERVES_RETAINED_SAVES THEN
    REPEAT CONJ_TAC THENL [slot_bounds_tac; slot_bounds_tac; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_incoming_return sp m1 target` ASSUME_TAC THENL
   [REWRITE_TAC[x64_incoming_return] THEN EXPAND_TAC "m1" THEN
    SUBGOAL_THEN `x64_load 8 (x64_store 8 (x64_dmem d) (W64 (sp + 376)) (U64 (x64_regs d RBP))) (W64 (sp + 384)) =
                  x64_load 8 (x64_dmem d) (W64 (sp + 384))` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL
       [slot_bounds_tac; slot_top_lt_tac];
      UNDISCH_TAC `x64_incoming_return sp (x64_dmem d) target` THEN REWRITE_TAC[x64_incoming_return]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_load 8 m1 (W64 (sp + 376)) = SOME (U64 (x64_regs d RBP))` ASSUME_TAC THENL
   [EXPAND_TAC "m1" THEN REWRITE_TAC[X64_LOAD_STORE_WORD]; ALL_TAC] THEN
  SUBGOAL_THEN `x64_dmem d1 = m1` ASSUME_TAC THENL
   [EXPAND_TAC "d1" THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_MEM]; ALL_TAC] THEN
  (* Step 2: PUSH R15 -> sp + 368 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_NUMERIC_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_NUMERIC_PUSH_STEP THEN
  MAP_EVERY EXISTS_TAC [`x64_push_r15`; `R15`; `sp + 368`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[X64_LEN_PUSH_R15; X64_DECODE_PUSH_R15];
    ASM_REWRITE_TAC[] THEN use_retained_code_tac X64_LEN_PUSH_R15;
    REWRITE_TAC[X64_LEN_PUSH_R15] THEN CONV_TAC NUM_REDUCE_CONV;
    EXPAND_TAC "d1" THEN REWRITE_TAC[X64_REGS_SET_REG; GSYM ADD_ASSOC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC X64_SAVES_WRITABLE_SLOT THEN EXISTS_TAC `sp:num` THEN
    REPEAT CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; slot_bounds_tac; slot_bounds_tac; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[X64_LEN_PUSH_R15; X64_W64_SITE_OFFSET] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_regs d1 R15 = x64_regs d R15` SUBST1_TAC THENL
   [EXPAND_TAC "d1" THEN REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM; distinctness "reg16"];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m2 = x64_store 8 m1 (W64 (sp + 368)) (U64 (x64_regs d R15))` THEN
  ABBREV_TAC `d2 = x64_set_reg (x64_set_mem d1 m2) RSP (W64 (sp + 368))` THEN
  SUBGOAL_THEN `x64_saves_writable m2 sp` ASSUME_TAC THENL
   [EXPAND_TAC "m2" THEN MATCH_MP_TAC X64_STORE_PRESERVES_SAVES_WRITABLE THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_retained_saves sp (x64_dmem d) m2` ASSUME_TAC THENL
   [EXPAND_TAC "m2" THEN MATCH_MP_TAC X64_STORE_PRESERVES_RETAINED_SAVES THEN
    REPEAT CONJ_TAC THENL [slot_bounds_tac; slot_bounds_tac; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_incoming_return sp m2 target` ASSUME_TAC THENL
   [REWRITE_TAC[x64_incoming_return] THEN EXPAND_TAC "m2" THEN
    SUBGOAL_THEN `x64_load 8 (x64_store 8 m1 (W64 (sp + 368)) (U64 (x64_regs d R15))) (W64 (sp + 384)) =
                  x64_load 8 m1 (W64 (sp + 384))` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL [slot_bounds_tac; slot_top_lt_tac];
      UNDISCH_TAC `x64_incoming_return sp m1 target` THEN REWRITE_TAC[x64_incoming_return]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_load 8 m2 (W64 (sp + 376)) = SOME (U64 (x64_regs d RBP)) /\
                x64_load 8 m2 (W64 (sp + 368)) = SOME (U64 (x64_regs d R15))`
    (CONJUNCTS_THEN ASSUME_TAC) THENL
   [EXPAND_TAC "m2" THEN CONJ_TAC THENL
     [SUBGOAL_THEN `x64_load 8 (x64_store 8 m1 (W64 (sp + 368)) (U64 (x64_regs d R15))) (W64 (sp + 376)) =
                    x64_load 8 m1 (W64 (sp + 376))` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL [slot_bounds_tac; slot_top_lt_tac];
        FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[X64_LOAD_STORE_WORD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_dmem d2 = m2` ASSUME_TAC THENL
   [EXPAND_TAC "d2" THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_MEM]; ALL_TAC] THEN
  (* Step 3: PUSH R14 -> sp + 360 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_NUMERIC_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_NUMERIC_PUSH_STEP THEN
  MAP_EVERY EXISTS_TAC [`x64_push_r14`; `R14`; `sp + 360`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[X64_LEN_PUSH_R14; X64_DECODE_PUSH_R14];
    ASM_REWRITE_TAC[] THEN use_retained_code_tac X64_LEN_PUSH_R14;
    REWRITE_TAC[X64_LEN_PUSH_R14] THEN CONV_TAC NUM_REDUCE_CONV;
    EXPAND_TAC "d2" THEN REWRITE_TAC[X64_REGS_SET_REG; GSYM ADD_ASSOC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC X64_SAVES_WRITABLE_SLOT THEN EXISTS_TAC `sp:num` THEN
    REPEAT CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; slot_bounds_tac; slot_bounds_tac; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[X64_LEN_PUSH_R14; X64_W64_SITE_OFFSET] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_regs d2 R14 = x64_regs d R14` SUBST1_TAC THENL
   [EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
    REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM; distinctness "reg16"];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m3 = x64_store 8 m2 (W64 (sp + 360)) (U64 (x64_regs d R14))` THEN
  ABBREV_TAC `d3 = x64_set_reg (x64_set_mem d2 m3) RSP (W64 (sp + 360))` THEN
  SUBGOAL_THEN `x64_saves_writable m3 sp` ASSUME_TAC THENL
   [EXPAND_TAC "m3" THEN MATCH_MP_TAC X64_STORE_PRESERVES_SAVES_WRITABLE THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_retained_saves sp (x64_dmem d) m3` ASSUME_TAC THENL
   [EXPAND_TAC "m3" THEN MATCH_MP_TAC X64_STORE_PRESERVES_RETAINED_SAVES THEN
    REPEAT CONJ_TAC THENL [slot_bounds_tac; slot_bounds_tac; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_incoming_return sp m3 target` ASSUME_TAC THENL
   [REWRITE_TAC[x64_incoming_return] THEN EXPAND_TAC "m3" THEN
    SUBGOAL_THEN `x64_load 8 (x64_store 8 m2 (W64 (sp + 360)) (U64 (x64_regs d R14))) (W64 (sp + 384)) =
                  x64_load 8 m2 (W64 (sp + 384))` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL [slot_bounds_tac; slot_top_lt_tac];
      UNDISCH_TAC `x64_incoming_return sp m2 target` THEN REWRITE_TAC[x64_incoming_return]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_load 8 m3 (W64 (sp + 376)) = SOME (U64 (x64_regs d RBP)) /\
                x64_load 8 m3 (W64 (sp + 368)) = SOME (U64 (x64_regs d R15)) /\
                x64_load 8 m3 (W64 (sp + 360)) = SOME (U64 (x64_regs d R14))`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [EXPAND_TAC "m3" THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `x64_load 8 (x64_store 8 m2 (W64 (sp + 360)) (U64 (x64_regs d R14))) (W64 (sp + 376)) =
                    x64_load 8 m2 (W64 (sp + 376))` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL [slot_bounds_tac; slot_top_lt_tac];
        FIRST_ASSUM ACCEPT_TAC];
      SUBGOAL_THEN `x64_load 8 (x64_store 8 m2 (W64 (sp + 360)) (U64 (x64_regs d R14))) (W64 (sp + 368)) =
                    x64_load 8 m2 (W64 (sp + 368))` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL [slot_bounds_tac; slot_top_lt_tac];
        FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[X64_LOAD_STORE_WORD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_dmem d3 = m3` ASSUME_TAC THENL
   [EXPAND_TAC "d3" THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_MEM]; ALL_TAC] THEN
  (* Step 4: PUSH R13 -> sp + 352 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_NUMERIC_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_NUMERIC_PUSH_STEP THEN
  MAP_EVERY EXISTS_TAC [`x64_push_r13`; `R13`; `sp + 352`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[X64_LEN_PUSH_R13; X64_DECODE_PUSH_R13];
    ASM_REWRITE_TAC[] THEN use_retained_code_tac X64_LEN_PUSH_R13;
    REWRITE_TAC[X64_LEN_PUSH_R13] THEN CONV_TAC NUM_REDUCE_CONV;
    EXPAND_TAC "d3" THEN REWRITE_TAC[X64_REGS_SET_REG; GSYM ADD_ASSOC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC X64_SAVES_WRITABLE_SLOT THEN EXISTS_TAC `sp:num` THEN
    REPEAT CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; slot_bounds_tac; slot_bounds_tac; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[X64_LEN_PUSH_R13; X64_W64_SITE_OFFSET] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_regs d3 R13 = x64_regs d R13` SUBST1_TAC THENL
   [EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
    REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM; distinctness "reg16"];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m4 = x64_store 8 m3 (W64 (sp + 352)) (U64 (x64_regs d R13))` THEN
  ABBREV_TAC `d4 = x64_set_reg (x64_set_mem d3 m4) RSP (W64 (sp + 352))` THEN
  SUBGOAL_THEN `x64_saves_writable m4 sp` ASSUME_TAC THENL
   [EXPAND_TAC "m4" THEN MATCH_MP_TAC X64_STORE_PRESERVES_SAVES_WRITABLE THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_retained_saves sp (x64_dmem d) m4` ASSUME_TAC THENL
   [EXPAND_TAC "m4" THEN MATCH_MP_TAC X64_STORE_PRESERVES_RETAINED_SAVES THEN
    REPEAT CONJ_TAC THENL [slot_bounds_tac; slot_bounds_tac; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_incoming_return sp m4 target` ASSUME_TAC THENL
   [REWRITE_TAC[x64_incoming_return] THEN EXPAND_TAC "m4" THEN
    SUBGOAL_THEN `x64_load 8 (x64_store 8 m3 (W64 (sp + 352)) (U64 (x64_regs d R13))) (W64 (sp + 384)) =
                  x64_load 8 m3 (W64 (sp + 384))` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL [slot_bounds_tac; slot_top_lt_tac];
      UNDISCH_TAC `x64_incoming_return sp m3 target` THEN REWRITE_TAC[x64_incoming_return]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_load 8 m4 (W64 (sp + 376)) = SOME (U64 (x64_regs d RBP)) /\
                x64_load 8 m4 (W64 (sp + 368)) = SOME (U64 (x64_regs d R15)) /\
                x64_load 8 m4 (W64 (sp + 360)) = SOME (U64 (x64_regs d R14)) /\
                x64_load 8 m4 (W64 (sp + 352)) = SOME (U64 (x64_regs d R13))`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [EXPAND_TAC "m4" THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `x64_load 8 (x64_store 8 m3 (W64 (sp + 352)) (U64 (x64_regs d R13))) (W64 (sp + 376)) =
                    x64_load 8 m3 (W64 (sp + 376))` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL [slot_bounds_tac; slot_top_lt_tac];
        FIRST_ASSUM ACCEPT_TAC];
      SUBGOAL_THEN `x64_load 8 (x64_store 8 m3 (W64 (sp + 352)) (U64 (x64_regs d R13))) (W64 (sp + 368)) =
                    x64_load 8 m3 (W64 (sp + 368))` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL [slot_bounds_tac; slot_top_lt_tac];
        FIRST_ASSUM ACCEPT_TAC];
      SUBGOAL_THEN `x64_load 8 (x64_store 8 m3 (W64 (sp + 352)) (U64 (x64_regs d R13))) (W64 (sp + 360)) =
                    x64_load 8 m3 (W64 (sp + 360))` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL [slot_bounds_tac; slot_top_lt_tac];
        FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[X64_LOAD_STORE_WORD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_dmem d4 = m4` ASSUME_TAC THENL
   [EXPAND_TAC "d4" THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_MEM]; ALL_TAC] THEN
  (* Step 5: PUSH R12 -> sp + 344 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_NUMERIC_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_NUMERIC_PUSH_STEP THEN
  MAP_EVERY EXISTS_TAC [`x64_push_r12`; `R12`; `sp + 344`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[X64_LEN_PUSH_R12; X64_DECODE_PUSH_R12];
    ASM_REWRITE_TAC[] THEN use_retained_code_tac X64_LEN_PUSH_R12;
    REWRITE_TAC[X64_LEN_PUSH_R12] THEN CONV_TAC NUM_REDUCE_CONV;
    EXPAND_TAC "d4" THEN REWRITE_TAC[X64_REGS_SET_REG; GSYM ADD_ASSOC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC X64_SAVES_WRITABLE_SLOT THEN EXISTS_TAC `sp:num` THEN
    REPEAT CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; slot_bounds_tac; slot_bounds_tac; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[X64_LEN_PUSH_R12; X64_W64_SITE_OFFSET] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_regs d4 R12 = x64_regs d R12` SUBST1_TAC THENL
   [EXPAND_TAC "d4" THEN EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
    REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM; distinctness "reg16"];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m5 = x64_store 8 m4 (W64 (sp + 344)) (U64 (x64_regs d R12))` THEN
  ABBREV_TAC `d5 = x64_set_reg (x64_set_mem d4 m5) RSP (W64 (sp + 344))` THEN
  SUBGOAL_THEN `x64_saves_writable m5 sp` ASSUME_TAC THENL
   [EXPAND_TAC "m5" THEN MATCH_MP_TAC X64_STORE_PRESERVES_SAVES_WRITABLE THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_retained_saves sp (x64_dmem d) m5` ASSUME_TAC THENL
   [EXPAND_TAC "m5" THEN MATCH_MP_TAC X64_STORE_PRESERVES_RETAINED_SAVES THEN
    REPEAT CONJ_TAC THENL [slot_bounds_tac; slot_bounds_tac; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_incoming_return sp m5 target` ASSUME_TAC THENL
   [REWRITE_TAC[x64_incoming_return] THEN EXPAND_TAC "m5" THEN
    SUBGOAL_THEN `x64_load 8 (x64_store 8 m4 (W64 (sp + 344)) (U64 (x64_regs d R12))) (W64 (sp + 384)) =
                  x64_load 8 m4 (W64 (sp + 384))` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL [slot_bounds_tac; slot_top_lt_tac];
      UNDISCH_TAC `x64_incoming_return sp m4 target` THEN REWRITE_TAC[x64_incoming_return]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_load 8 m5 (W64 (sp + 376)) = SOME (U64 (x64_regs d RBP)) /\
                x64_load 8 m5 (W64 (sp + 368)) = SOME (U64 (x64_regs d R15)) /\
                x64_load 8 m5 (W64 (sp + 360)) = SOME (U64 (x64_regs d R14)) /\
                x64_load 8 m5 (W64 (sp + 352)) = SOME (U64 (x64_regs d R13)) /\
                x64_load 8 m5 (W64 (sp + 344)) = SOME (U64 (x64_regs d R12))`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [EXPAND_TAC "m5" THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `x64_load 8 (x64_store 8 m4 (W64 (sp + 344)) (U64 (x64_regs d R12))) (W64 (sp + 376)) =
                    x64_load 8 m4 (W64 (sp + 376))` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL [slot_bounds_tac; slot_top_lt_tac];
        FIRST_ASSUM ACCEPT_TAC];
      SUBGOAL_THEN `x64_load 8 (x64_store 8 m4 (W64 (sp + 344)) (U64 (x64_regs d R12))) (W64 (sp + 368)) =
                    x64_load 8 m4 (W64 (sp + 368))` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL [slot_bounds_tac; slot_top_lt_tac];
        FIRST_ASSUM ACCEPT_TAC];
      SUBGOAL_THEN `x64_load 8 (x64_store 8 m4 (W64 (sp + 344)) (U64 (x64_regs d R12))) (W64 (sp + 360)) =
                    x64_load 8 m4 (W64 (sp + 360))` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL [slot_bounds_tac; slot_top_lt_tac];
        FIRST_ASSUM ACCEPT_TAC];
      SUBGOAL_THEN `x64_load 8 (x64_store 8 m4 (W64 (sp + 344)) (U64 (x64_regs d R12))) (W64 (sp + 352)) =
                    x64_load 8 m4 (W64 (sp + 352))` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL [slot_bounds_tac; slot_top_lt_tac];
        FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[X64_LOAD_STORE_WORD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_dmem d5 = m5` ASSUME_TAC THENL
   [EXPAND_TAC "d5" THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_MEM]; ALL_TAC] THEN
  (* Step 6: PUSH RBX -> sp + 336 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_NUMERIC_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_NUMERIC_PUSH_STEP THEN
  MAP_EVERY EXISTS_TAC [`x64_push_rbx`; `RBX`; `sp + 336`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[X64_LEN_PUSH_RBX; X64_DECODE_PUSH_RBX];
    ASM_REWRITE_TAC[] THEN use_retained_code_tac X64_LEN_PUSH_RBX;
    REWRITE_TAC[X64_LEN_PUSH_RBX] THEN CONV_TAC NUM_REDUCE_CONV;
    EXPAND_TAC "d5" THEN REWRITE_TAC[X64_REGS_SET_REG; GSYM ADD_ASSOC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC X64_SAVES_WRITABLE_SLOT THEN EXISTS_TAC `sp:num` THEN
    REPEAT CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; slot_bounds_tac; slot_bounds_tac; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[X64_LEN_PUSH_RBX; X64_W64_SITE_OFFSET] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_regs d5 RBX = x64_regs d RBX` SUBST1_TAC THENL
   [EXPAND_TAC "d5" THEN EXPAND_TAC "d4" THEN EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
    REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM; distinctness "reg16"];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m6 = x64_store 8 m5 (W64 (sp + 336)) (U64 (x64_regs d RBX))` THEN
  ABBREV_TAC `d6 = x64_set_reg (x64_set_mem d5 m6) RSP (W64 (sp + 336))` THEN
  SUBGOAL_THEN `x64_retained_saves sp (x64_dmem d) m6` ASSUME_TAC THENL
   [EXPAND_TAC "m6" THEN MATCH_MP_TAC X64_STORE_PRESERVES_RETAINED_SAVES THEN
    REPEAT CONJ_TAC THENL [slot_bounds_tac; slot_bounds_tac; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_incoming_return sp m6 target` ASSUME_TAC THENL
   [REWRITE_TAC[x64_incoming_return] THEN EXPAND_TAC "m6" THEN
    SUBGOAL_THEN `x64_load 8 (x64_store 8 m5 (W64 (sp + 336)) (U64 (x64_regs d RBX))) (W64 (sp + 384)) =
                  x64_load 8 m5 (W64 (sp + 384))` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL [slot_bounds_tac; slot_top_lt_tac];
      UNDISCH_TAC `x64_incoming_return sp m5 target` THEN REWRITE_TAC[x64_incoming_return]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_load 8 m6 (W64 (sp + 376)) = SOME (U64 (x64_regs d RBP)) /\
                x64_load 8 m6 (W64 (sp + 368)) = SOME (U64 (x64_regs d R15)) /\
                x64_load 8 m6 (W64 (sp + 360)) = SOME (U64 (x64_regs d R14)) /\
                x64_load 8 m6 (W64 (sp + 352)) = SOME (U64 (x64_regs d R13)) /\
                x64_load 8 m6 (W64 (sp + 344)) = SOME (U64 (x64_regs d R12)) /\
                x64_load 8 m6 (W64 (sp + 336)) = SOME (U64 (x64_regs d RBX))`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [EXPAND_TAC "m6" THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `x64_load 8 (x64_store 8 m5 (W64 (sp + 336)) (U64 (x64_regs d RBX))) (W64 (sp + 376)) =
                    x64_load 8 m5 (W64 (sp + 376))` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL [slot_bounds_tac; slot_top_lt_tac];
        FIRST_ASSUM ACCEPT_TAC];
      SUBGOAL_THEN `x64_load 8 (x64_store 8 m5 (W64 (sp + 336)) (U64 (x64_regs d RBX))) (W64 (sp + 368)) =
                    x64_load 8 m5 (W64 (sp + 368))` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL [slot_bounds_tac; slot_top_lt_tac];
        FIRST_ASSUM ACCEPT_TAC];
      SUBGOAL_THEN `x64_load 8 (x64_store 8 m5 (W64 (sp + 336)) (U64 (x64_regs d RBX))) (W64 (sp + 360)) =
                    x64_load 8 m5 (W64 (sp + 360))` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL [slot_bounds_tac; slot_top_lt_tac];
        FIRST_ASSUM ACCEPT_TAC];
      SUBGOAL_THEN `x64_load 8 (x64_store 8 m5 (W64 (sp + 336)) (U64 (x64_regs d RBX))) (W64 (sp + 352)) =
                    x64_load 8 m5 (W64 (sp + 352))` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL [slot_bounds_tac; slot_top_lt_tac];
        FIRST_ASSUM ACCEPT_TAC];
      SUBGOAL_THEN `x64_load 8 (x64_store 8 m5 (W64 (sp + 336)) (U64 (x64_regs d RBX))) (W64 (sp + 344)) =
                    x64_load 8 m5 (W64 (sp + 344))` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL [slot_bounds_tac; slot_top_lt_tac];
        FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[X64_LOAD_STORE_WORD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_dmem d6 = m6` ASSUME_TAC THENL
   [EXPAND_TAC "d6" THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_MEM]; ALL_TAC] THEN
  (* Step 7: SUB RSP, 328 -> setupPC = 1498273 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_NUMERIC_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_NUMERIC_RESERVE_STEP THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN use_retained_code_tac X64_LEN_RESERVE_FRAME; ALL_TAC] THEN
  REWRITE_TAC[X64_W64_SITE_OFFSET] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_setup_pc] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN `x64_dmem (x64_reserved_data d6) = m6` ASSUME_TAC THENL
   [REWRITE_TAC[x64_reserved_data; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THENL
   [REWRITE_TAC[x64_reserved_data; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_REGS_SET_REG] THEN EXPAND_TAC "d6" THEN
    REWRITE_TAC[X64_REGS_SET_REG; X64_W64_SUB_328];
    X_GEN_TAC `r:reg16` THEN DISCH_TAC THEN
    REWRITE_TAC[x64_reserved_data; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_FLAGS] THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "d6" THEN EXPAND_TAC "d5" THEN EXPAND_TAC "d4" THEN EXPAND_TAC "d3" THEN
    EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
    REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM] THEN ASM_REWRITE_TAC[]]);;

let X64_ELF_EMBEDDED_MAIN_PROLOGUE = prove
 (`!f bias value old.
     elf_file_at f 1494160 x64_main_prologue /\
     2642696 + bias < WORD64_MOD ==>
     x64_bytes_at (elf_install_image f bias elf_checker_relocations value old)
       (x64_main_pc bias) x64_main_prologue`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[x64_main_pc] THEN
  SUBGOAL_THEN `W64 (1498256 + bias) = W64 ((1494160 + 4096) + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[X64_LEN_MAIN_PROLOGUE] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: Caller Return Frame Protection (`X64MainReturnFrame.v`)           *)
(* ------------------------------------------------------------------------- *)
let x64_higher_mem = new_definition
 `x64_higher_mem (sp:num) (m:word64->byte8 option) (q:word64) : byte8 option =
    if sp + 384 <= U64 q then m q else NONE`;;

let x64_loaded_image = new_definition
 `x64_loaded_image (sub:word64->byte8 option) (sup:word64->byte8 option) <=>
    !q b. sub q = SOME b ==> sup q = SOME b`;;

let x64_restores_frame = new_definition
 `x64_restores_frame (bias:num) (called:x64_state) (resumed:x64_state) <=>
    let old = x64_machine called in
    let now = x64_machine resumed in
    x64_load 8 (x64_dmem old) (x64_regs old RSP) = SOME (U64 (x64_pc resumed)) /\
    x64_regs now RSP = w64_add (x64_regs old RSP) (W64 8) /\
    (!i. i < 16 ==>
       x64_dmem now (w64_offset (x64_regs now RSP) i) =
       x64_dmem old (w64_offset (x64_regs now RSP) i)) /\
    (!i. i < 207 ==>
       x64_dmem now (w64_offset (W64 (1499827 + bias)) i) =
       x64_dmem old (w64_offset (W64 (1499827 + bias)) i))`;;

let X64_HIGHER_LOADED = prove
 (`!sp m. x64_loaded_image (x64_higher_mem sp m) m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_loaded_image; x64_higher_mem] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"]);;

let X64_RETAINED_RETURN = prove
 (`!sp prior now target.
     sp + 392 < WORD64_MOD /\
     x64_loaded_image (x64_higher_mem sp prior) now /\
     x64_incoming_return sp prior target ==>
     x64_incoming_return sp now target`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_incoming_return; x64_loaded_image] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `x64_load 8 now (W64 (sp + 384)) = x64_load 8 prior (W64 (sp + 384))`
    SUBST1_TAC THENL
   [MATCH_MP_TAC X64_LOAD_EXT THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?b:byte8. prior (w64_offset (W64 (sp + 384)) i) = SOME b`
      (X_CHOOSE_THEN `b:byte8` ASSUME_TAC) THENL
     [REWRITE_TAC[GSYM x64_owned] THEN
      MP_TAC (SPECL [`8`; `prior:word64->byte8 option`; `W64 (sp + 384)`] X64_LOAD_OWNED) THEN
      DISCH_THEN (fun eq ->
        MP_TAC (EQ_MP eq (EXISTS (`?v. x64_load 8 prior (W64 (sp + 384)) = SOME v`, `U64 target`)
                            (ASSUME `x64_load 8 prior (W64 (sp + 384)) = SOME (U64 target)`)))) THEN
      DISCH_THEN (fun hall -> MATCH_MP_TAC hall THEN FIRST_ASSUM ACCEPT_TAC);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[x64_higher_mem] THEN
    SUBGOAL_THEN `sp + 384 <= U64 (w64_offset (W64 (sp + 384)) i)` (fun h -> REWRITE_TAC[h]) THENL
     [REWRITE_TAC[X64_W64_OFFSET_W64; U64_W64] THEN
      SUBGOAL_THEN `((sp + 384) + i) MOD WORD64_MOD = (sp + 384) + i` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN CONJ_TAC THENL
         [REWRITE_TAC[GSYM ADD_ASSOC; LT_ADD_LCANCEL] THEN
          SUBGOAL_THEN `392 = 384 + 8` SUBST1_TAC THENL
           [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
          FIRST_ASSUM ACCEPT_TAC];
        REWRITE_TAC[LE_ADD]];
      FIRST_ASSUM ACCEPT_TAC];
    FIRST_ASSUM ACCEPT_TAC]);;

let X64_STORE_BELOW_RETURN = prove
 (`!sp m pos v target.
     sp + 392 < WORD64_MOD /\ pos + 8 <= sp + 384 /\ x64_incoming_return sp m target ==>
     x64_incoming_return sp (x64_store 8 m (W64 pos) v) target`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_incoming_return] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
    `x64_load 8 (x64_store 8 m (W64 pos) v) (W64 (sp + 384)) = x64_load 8 m (W64 (sp + 384))`
    SUBST1_TAC THENL
   [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
      FIRST_ASSUM ACCEPT_TAC];
    FIRST_ASSUM ACCEPT_TAC]);;

let X64_RESTORE_RETURN = prove
 (`!bias called resumed target old_slot.
     x64_output_loaded (x64_dmem (x64_machine called)) bias /\
     x64_load 8 (x64_dmem (x64_machine called)) (w64_add (x64_regs (x64_machine called) RSP) (W64 8)) =
       SOME old_slot /\
     x64_load 8 (x64_dmem (x64_machine called))
       (w64_add (w64_add (x64_regs (x64_machine called) RSP) (W64 8)) (W64 8)) =
       SOME (U64 target) /\
     x64_restores_frame bias called resumed ==>
     x64_load 8 (x64_dmem (x64_machine called)) (x64_regs (x64_machine called) RSP) =
       SOME (U64 (x64_pc resumed)) /\
     x64_regs (x64_machine resumed) RSP = w64_add (x64_regs (x64_machine called) RSP) (W64 8) /\
     x64_output_loaded (x64_dmem (x64_machine resumed)) bias /\
     x64_load 8 (x64_dmem (x64_machine resumed)) (x64_regs (x64_machine resumed) RSP) =
       SOME old_slot /\
     x64_load 8 (x64_dmem (x64_machine resumed)) (w64_add (x64_regs (x64_machine resumed) RSP) (W64 8)) =
       SOME (U64 target)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_restores_frame; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
   [(* Output 207 bytes preserved *)
    REWRITE_TAC[x64_output_loaded; X64_BYTES_AT_INDEX] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `i < 207` ASSUME_TAC THENL
     [UNDISCH_TAC `i < LENGTH x64_output_text` THEN REWRITE_TAC[X64_OUTPUT_TEXT_LENGTH]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `x64_output_loaded (x64_dmem (x64_machine called)) bias` THEN
    REWRITE_TAC[x64_output_loaded; X64_BYTES_AT_INDEX] THEN
    DISCH_THEN (fun hall -> MATCH_MP_TAC hall THEN FIRST_ASSUM ACCEPT_TAC);
    (* First stack word at resumed RSP preserved *)
    SUBGOAL_THEN
      `x64_load 8 (x64_dmem (x64_machine resumed)) (x64_regs (x64_machine resumed) RSP) =
       x64_load 8 (x64_dmem (x64_machine called)) (x64_regs (x64_machine resumed) RSP)`
      SUBST1_TAC THENL
     [MATCH_MP_TAC X64_LOAD_EXT THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `8` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[]];
    (* Second stack word (caller return target) at resumed RSP + 8 preserved *)
    SUBGOAL_THEN
      `x64_load 8 (x64_dmem (x64_machine resumed)) (w64_add (x64_regs (x64_machine resumed) RSP) (W64 8)) =
       x64_load 8 (x64_dmem (x64_machine called)) (w64_add (x64_regs (x64_machine resumed) RSP) (W64 8))`
      SUBST1_TAC THENL
     [MATCH_MP_TAC X64_LOAD_EXT THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `!p. w64_add p (W64 8) = w64_offset p 8` (fun h -> REWRITE_TAC[h; X64_W64_OFFSET_ADD]) THENL
       [GEN_TAC THEN REWRITE_TAC[w64_add; w64_offset; U64_W64; WORD64_MOD] THEN
        AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
        ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN `16 = 8 + 8` SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: Concrete 38-Byte `X64MainArgv` & 16-Step `main` Entry Capstone    *)
(* ------------------------------------------------------------------------- *)
let x64_save_argv = new_definition `x64_save_argv : byte8 list = MAP B8 [73; 137; 246]`;;
let x64_check_argc = new_definition `x64_check_argc : byte8 list = MAP B8 [131; 255; 2]`;;
let x64_jl_usage = new_definition `x64_jl_usage : byte8 list = MAP B8 [15; 140; 24; 3; 0; 0]`;;
let x64_save_argc = new_definition `x64_save_argc : byte8 list = MAP B8 [137; 253]`;;
let x64_first_arg = new_definition `x64_first_arg : byte8 list = MAP B8 [77; 139; 126; 8]`;;
let x64_option_ptr = new_definition
 `x64_option_ptr : byte8 list = MAP B8 [72; 141; 53; 250; 49; 233; 255]`;;
let x64_option_len = new_definition `x64_option_len : byte8 list = MAP B8 [186; 7; 0; 0; 0]`;;
let x64_pass_arg = new_definition `x64_pass_arg : byte8 list = MAP B8 [76; 137; 255]`;;
let x64_cmp_call = new_definition `x64_cmp_call : byte8 list = MAP B8 [232; 121; 81; 17; 0]`;;

let x64_argv_text = new_definition
 `x64_argv_text : byte8 list =
    APPEND x64_save_argv
      (APPEND x64_check_argc
        (APPEND x64_jl_usage
          (APPEND x64_save_argc
            (APPEND x64_first_arg
              (APPEND x64_option_ptr
                (APPEND x64_option_len
                  (APPEND x64_pass_arg x64_cmp_call)))))))`;;

let x64_jobs_text = new_definition
 `x64_jobs_text : byte8 list = MAP B8 [45; 45; 106; 111; 98; 115; 61; 0]`;;

let x64_argv_at = new_definition
 `x64_argv_at (m:word64->byte8 option) (bias:num) <=>
    x64_bytes_at m (W64 (1498273 + bias)) x64_argv_text`;;

let x64_jobs_at = new_definition
 `x64_jobs_at (m:word64->byte8 option) (bias:num) <=>
    x64_bytes_at m (W64 (3764 + bias)) x64_jobs_text`;;

let x64_argc_lt_2 = new_definition
 `x64_argc_lt_2 (w:word64) <=>
    x64_lo32 (U64 w) < 2 \/ 2147483648 <= x64_lo32 (U64 w)`;;

let x64_argv_checked = new_definition
 `x64_argv_checked (d:x64_data) =
    x64_set_flags (x64_set_reg d R14 (x64_regs d RSI))
      (x64_cmp_flags32 (x64_lo32 (U64 (x64_regs d RDI))) (x64_lo32 2))`;;

let x64_saved_count = new_definition
 `x64_saved_count (d:x64_data) =
    x64_set_reg d RBP (W64 (x64_lo32 (U64 (x64_regs d RDI))))`;;

let x64_compare_args = new_definition
 `x64_compare_args (bias:num) (d:x64_data) (arg:word64) =
    let loaded = x64_set_reg (x64_saved_count d) R15 arg in
    let ptr = x64_set_reg loaded RSI (W64 (3764 + bias)) in
    x64_set_reg (x64_set_reg ptr RDX (W64 7)) RDI arg`;;

let X64_LEN_ARGV_TEXT = prove
 (`LENGTH x64_argv_text = 38`,
  REWRITE_TAC[x64_argv_text; x64_save_argv; x64_check_argc; x64_jl_usage; x64_save_argc;
              x64_first_arg; x64_option_ptr; x64_option_len; x64_pass_arg; x64_cmp_call;
              LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_LEN_JOBS_TEXT = prove
 (`LENGTH x64_jobs_text = 8`,
  REWRITE_TAC[x64_jobs_text; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_ARGV_SLICES = prove
 (`!m bias.
     x64_argv_at m bias ==>
     x64_bytes_at m (W64 (1498273 + bias)) x64_save_argv /\
     x64_bytes_at m (W64 (1498276 + bias)) x64_check_argc /\
     x64_bytes_at m (W64 (1498279 + bias)) x64_jl_usage /\
     x64_bytes_at m (W64 (1498285 + bias)) x64_save_argc /\
     x64_bytes_at m (W64 (1498287 + bias)) x64_first_arg /\
     x64_bytes_at m (W64 (1498291 + bias)) x64_option_ptr /\
     x64_bytes_at m (W64 (1498298 + bias)) x64_option_len /\
     x64_bytes_at m (W64 (1498303 + bias)) x64_pass_arg /\
     x64_bytes_at m (W64 (1498306 + bias)) x64_cmp_call`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_argv_at; x64_argv_text; X64_BYTES_AT_APPEND; X64_W64_SITE_OFFSET] THEN
  REWRITE_TAC[x64_save_argv; x64_check_argc; x64_jl_usage; x64_save_argc;
              x64_first_arg; x64_option_ptr; x64_option_len; x64_pass_arg;
              LENGTH_MAP; LENGTH] THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_save_argv; GSYM x64_check_argc; GSYM x64_jl_usage; GSYM x64_save_argc;
              GSYM x64_first_arg; GSYM x64_option_ptr; GSYM x64_option_len; GSYM x64_pass_arg] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_ELF_EMBEDDED_ARGV_TEXT = prove
 (`!f bias value old.
     elf_file_at f 1494177 x64_argv_text /\
     2642696 + bias < WORD64_MOD ==>
     x64_argv_at (elf_install_image f bias elf_checker_relocations value old) bias`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[x64_argv_at] THEN
  SUBGOAL_THEN `W64 (1498273 + bias) = W64 ((1494177 + 4096) + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[X64_LEN_ARGV_TEXT] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* Concrete byte decodings for all 9 instructions of `x64_argv_text` *)
let X64_DECODE_SAVE_ARGV = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_save_argv tail) =
     SOME (XMov64 (XReg R14) (XRM (XReg RSI)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_save_argv] THEN tail_decode_eval_p);;

let X64_DECODE_NUM_CHECK_ARGC_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_check_argc tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_check_argc] THEN tail_decode_eval_p);;

let X64_DECODE_EXTRA_CHECK_ARGC = prove
 (`!tail. x64_decode_extra (APPEND x64_check_argc tail) = SOME (XCmp32 RDI (W64 2), 3)`,
  GEN_TAC THEN REWRITE_TAC[x64_check_argc] THEN extra_eval_p);;

let X64_JL_USAGE_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_jl_usage tail) =
     w64_add (w64_offset p 6) (W64 792)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_jl_usage; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_p) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_JL_USAGE = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_jl_usage tail) = SOME (XJumpIf CL [], 6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_jl_usage; MAP; APPEND] THEN
  step_eval_p [x64_decode_at] THEN
  step_eval_p [x64_relative_cond; x64_decode_cond; x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_p) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 15) (CONS (B8 140) (CONS (B8 24) (CONS (B8 3) (CONS (B8 0) (CONS (B8 0) tail)))))) =
     w64_add (w64_offset p 6) (W64 792)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_jl_usage; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_JL_USAGE_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_SAVE_ARGC = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_save_argc tail) =
     SOME (XMov32 (XReg RBP) (XReg RDI), 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_save_argc] THEN tail_decode_eval_p);;

let X64_DECODE_FIRST_ARG = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_first_arg tail) =
     SOME (XMov64 (XReg R15) (XRM (XMem (MK_addr R14 NONE (W64 8)))), 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_first_arg] THEN tail_decode_eval_p);;

let X64_DECODE_NUM_OPTION_PTR_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_option_ptr tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_option_ptr] THEN tail_decode_eval_p);;

let X64_DECODE_EXTRA_OPTION_PTR = prove
 (`!tail.
     x64_decode_extra (APPEND x64_option_ptr tail) =
     SOME (XLeaRip RSI (W64 (WORD64_MOD - 1494534)), 7)`,
  GEN_TAC THEN REWRITE_TAC[x64_option_ptr] THEN extra_eval_p THEN
  REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_DECODE_NUM_OPTION_LEN_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_option_len tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_option_len] THEN tail_decode_eval_p);;

let X64_DECODE_EXTRA_OPTION_LEN = prove
 (`!tail.
     x64_decode_extra (APPEND x64_option_len tail) = SOME (XImm32 RDX 7, 5)`,
  GEN_TAC THEN REWRITE_TAC[x64_option_len] THEN extra_eval_p);;

let X64_DECODE_PASS_ARG = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_pass_arg tail) =
     SOME (XMov64 (XReg RDI) (XRM (XReg R15)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_pass_arg] THEN tail_decode_eval_p);;

let X64_CMP_CALL_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_cmp_call tail) =
     w64_add (w64_offset p 5) (W64 1134969)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_cmp_call; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_p) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_CMP_CALL = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_cmp_call tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_cmp_call; MAP; APPEND] THEN
  step_eval_p [x64_decode_at] THEN step_eval_p [x64_relative] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_p) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 232) (CONS (B8 121) (CONS (B8 81) (CONS (B8 17) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 1134969)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_cmp_call; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_CMP_CALL_TARGET));
    REWRITE_TAC[]]);;

(* Signed 32-bit `CMP EDI, 2` + `JL` flag equivalence *)
let X64_SIGNED_ARGC_LT_2 = prove
 (`!w.
     x64_test_cond CL (x64_cmp_flags32 (x64_lo32 (U64 w)) (x64_lo32 2)) <=>
     x64_argc_lt_2 w`,
  GEN_TAC THEN
  REWRITE_TAC[x64_test_cond; x64_cmp_flags32; x64_flags32; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[fl_sf; fl_ofl; x64_argc_lt_2; x64_lo32; MOD_MOD_REFL] THEN
  SUBGOAL_THEN `2 MOD 4294967296 = 2` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `2147483648 <= 2 <=> F` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `4294967296 - 2 = 4294967294` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `U64 w MOD 4294967296 < 4294967296` MP_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SPEC_TAC (`U64 w MOD 4294967296`, `x:num`) THEN
  X_GEN_TAC `x:num` THEN DISCH_TAC THEN
  DISJ_CASES_TAC (SPECL [`x:num`; `2`] LTE_CASES) THENL
   [(* Case 1: x < 2 -> sx = F, v = x + 4294967294 >= 2147483648 -> sv = T -> ~(T <=> F) = T *)
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `2147483648 <= x <=> F` SUBST1_TAC THENL
     [REWRITE_TAC[NOT_LE] THEN MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `x + 4294967294 < 4294967296` ASSUME_TAC THENL
     [SUBGOAL_THEN `4294967296 = 2 + 4294967294` SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[LT_ADD_RCANCEL]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN
    SUBGOAL_THEN `2147483648 <= x + 4294967294` ASSUME_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `4294967294` THEN CONJ_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[LE_ADDR]];
      ASM_REWRITE_TAC[]];
    (* 2 <= x: split at 2147483648 *)
    SUBGOAL_THEN `x < 2 <=> F` SUBST1_TAC THENL [ASM_REWRITE_TAC[NOT_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `x + 4294967294 = 4294967296 + (x - 2)` SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [GSYM (SPECL [`x + 4294967294`; `4294967296 + (x - 2)`; `2`] EQ_ADD_RCANCEL)] THEN
      REWRITE_TAC[GSYM ADD_ASSOC] THEN
      SUBGOAL_THEN `(x - 2) + 2 = x` SUBST1_TAC THENL
       [MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `4294967294 + 2 = 4294967296` SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; MATCH_ACCEPT_TAC ADD_SYM];
      ALL_TAC] THEN
    REWRITE_TAC[MOD_ADD_SELF_L] THEN
    SUBGOAL_THEN `x - 2 < 4294967296` ASSUME_TAC THENL
     [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `x:num` THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM (MATCH_MP SUB_ADD (ASSUME `2 <= x`))] THEN
      REWRITE_TAC[LE_ADD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN
    DISJ_CASES_TAC (SPECL [`x:num`; `2147483648`] LTE_CASES) THENL
     [(* Case 2: 2 <= x < 2147483648 -> sx = F, x - 2 < 2147483648 -> sv = F -> F *)
      SUBGOAL_THEN `2147483648 <= x <=> F` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[NOT_LE]; ALL_TAC] THEN
      SUBGOAL_THEN `2147483648 <= x - 2 <=> F` SUBST1_TAC THENL
       [REWRITE_TAC[NOT_LE] THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `x:num` THEN
        ASM_REWRITE_TAC[] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM (MATCH_MP SUB_ADD (ASSUME `2 <= x`))] THEN
        REWRITE_TAC[LE_ADD];
        REWRITE_TAC[]];
      (* Case 3: 2147483648 <= x < 4294967296 -> sx = T, fl_ofl = ~sv -> ~(sv <=> ~sv) = T *)
      ASM_REWRITE_TAC[] THEN BOOL_CASES_TAC `2147483648 <= x - 2` THEN REWRITE_TAC[]]]);;

(* 3-step `argc` branch from `setupPC = 1498273 + bias` *)
let X64_MAIN_ARGC_BRANCH = prove
 (`!bias d Q.
     x64_argv_at (x64_dmem d) bias /\
     Q (MK_x64_state (x64_argv_checked d)
          (W64 ((if x64_argc_lt_2 (x64_regs d RDI) then 1499077 else 1498285) + bias))) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (x64_setup_pc bias))`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_ARGV_SLICES (ASSUME `x64_argv_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: MOV R14, RSI *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN REWRITE_TAC[x64_setup_pc] THEN
  MATCH_MP_TAC X64_NUMERIC_MOVE_STEP THEN
  MAP_EVERY EXISTS_TAC [`x64_save_argv`; `R14`; `RSI`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[X64_DECODE_SAVE_ARGV];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_save_argv; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[X64_W64_SITE_OFFSET] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ABBREV_TAC `d1 = x64_set_reg d R14 (x64_regs d RSI)` THEN
  (* Step 2: CMP EDI, 2 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem d1) (W64 (1498276 + bias)) 15 = APPEND x64_check_argc r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d1" THEN REWRITE_TAC[X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_check_argc; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_CHECK_ARGC_NONE; X64_DECODE_EXTRA_CHECK_ARGC;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN
    `x64_set_flags d1 (x64_cmp_flags32 (x64_lo32 (U64 (x64_regs d1 RDI))) (x64_lo32 (U64 (W64 2)))) =
     x64_argv_checked d` SUBST1_TAC THENL
   [EXPAND_TAC "d1" THEN
    REWRITE_TAC[x64_argv_checked; X64_REGS_SET_REG; distinctness "reg16"; U64_W64; WORD64_MOD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  (* Step 3: JL +792 -> 1499077 or 1498285 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem (x64_argv_checked d)) (W64 (1498279 + bias)) 15 = APPEND x64_jl_usage r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_argv_checked; X64_DMEM_SET_FLAGS; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_jl_usage; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_JL_USAGE; X64_JL_USAGE_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `1498279 + 6 = 1498285` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1498285 + bias) + 792 = 1499077 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1498285 + bias) + 792 = (1498285 + 792) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_test_cond CL (x64_stat (x64_argv_checked d)) <=> x64_argc_lt_2 (x64_regs d RDI)`
    SUBST1_TAC THENL
   [REWRITE_TAC[x64_argv_checked; x64_set_flags; x64_stat; X64_SIGNED_ARGC_LT_2]; ALL_TAC] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC X64_TERMINATES_BASE THEN
  UNDISCH_TAC `(Q:x64_state->bool) (MK_x64_state (x64_argv_checked d) (W64 ((if x64_argc_lt_2 (x64_regs d RDI) then 1499077 else 1498285) + bias)))` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

(* 6-step `strncmp@PLT` setup & call from `1498285 + bias` -> `2633280 + bias` *)
let X64_MAIN_COMPARE_CALL = prove
 (`!bias d arg slotOld Q.
     x64_argv_at (x64_dmem d) bias /\
     x64_load 8 (x64_dmem d) (w64_offset (x64_regs d R14) 8) = SOME (U64 arg) /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     Q (MK_x64_state (x64_call_state (x64_compare_args bias d arg) (W64 (1498311 + bias)))
          (W64 (2633280 + bias))) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1498285 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_ARGV_SLICES (ASSUME `x64_argv_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: MOV EBP, EDI *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498285 + bias)) 15 = APPEND x64_save_argc r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_save_argc; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_SAVE_ARGC; x64_interp_all; x64_read_rm_all; x64_write_rm_all;
                  BYTES_MODULUS_4; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN
    `U64 (W64 (U64 (x64_regs d RDI) MOD 4294967296)) MOD 4294967296 = x64_lo32 (U64 (x64_regs d RDI))`
    SUBST1_TAC THENL
   [MP_TAC (SPEC `U64 (x64_regs d RDI)` X64_LO32_W64_LO32) THEN
    REWRITE_TAC[x64_lo32] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM x64_saved_count] THEN
  ABBREV_TAC `da = x64_saved_count d` THEN
  (* Step 2: MOV R15, [R14 + 8] *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem da) (W64 (1498287 + bias)) 15 = APPEND x64_first_arg r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "da" THEN REWRITE_TAC[x64_saved_count; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_first_arg; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_FIRST_ARG; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                  x64_read_mem_all; X64_WRITE_REG64; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN
    `x64_load 8 (x64_dmem da) (x64_eval_addr da (MK_addr R14 NONE (W64 8))) = SOME (U64 arg)`
    SUBST1_TAC THENL
   [EXPAND_TAC "da" THEN
    REWRITE_TAC[x64_saved_count; X64_DMEM_SET_REG; x64_eval_addr; X64_REGS_SET_REG;
                distinctness "reg16"; U64_W64; WORD64_MOD; ADD_CLAUSES] THEN
    CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[GSYM w64_offset] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[W64_U64] THEN
  ABBREV_TAC `dv = x64_set_reg da R15 arg` THEN
  (* Step 3: LEA RSI, [RIP - 1494534] -> 3764 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem dv) (W64 (1498291 + bias)) 15 = APPEND x64_option_ptr r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "dv" THEN EXPAND_TAC "da" THEN
      REWRITE_TAC[x64_saved_count; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_option_ptr; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_OPTION_PTR_NONE; X64_DECODE_EXTRA_OPTION_PTR;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN
    `w64_add (W64 (1498298 + bias)) (W64 (WORD64_MOD - 1494534)) = W64 (3764 + bias)`
    SUBST1_TAC THENL
   [MATCH_MP_TAC X64_W64_SITE_SUB THEN REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ABBREV_TAC `dp = x64_set_reg dv RSI (W64 (3764 + bias))` THEN
  (* Step 4: MOV EDX, 7 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN `?r4. x64_current_bytes (x64_dmem dp) (W64 (1498298 + bias)) 15 = APPEND x64_option_len r4`
    (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "dp" THEN EXPAND_TAC "dv" THEN EXPAND_TAC "da" THEN
      REWRITE_TAC[x64_saved_count; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_option_len; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_OPTION_LEN_NONE; X64_DECODE_EXTRA_OPTION_LEN;
                  x64_run_extra_all; x64_lo32; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ABBREV_TAC `dn = x64_set_reg dp RDX (W64 7)` THEN
  (* Step 5: MOV RDI, R15 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  MATCH_MP_TAC X64_NUMERIC_MOVE_STEP THEN
  MAP_EVERY EXISTS_TAC [`x64_pass_arg`; `RDI`; `R15`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[X64_DECODE_PASS_ARG];
    EXPAND_TAC "dn" THEN EXPAND_TAC "dp" THEN EXPAND_TAC "dv" THEN EXPAND_TAC "da" THEN
    REWRITE_TAC[x64_saved_count; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_pass_arg; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[X64_W64_SITE_OFFSET] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_set_reg dn RDI (x64_regs dn R15) = x64_compare_args bias d arg` SUBST1_TAC THENL
   [EXPAND_TAC "dn" THEN EXPAND_TAC "dp" THEN EXPAND_TAC "dv" THEN EXPAND_TAC "da" THEN
    REWRITE_TAC[x64_compare_args; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    AP_TERM_TAC THEN REWRITE_TAC[X64_REGS_SET_REG; distinctness "reg16"];
    ALL_TAC] THEN
  (* Step 6: CALL strncmp@PLT (+1134969 -> 2633280 + bias) *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN
    `?r6. x64_current_bytes (x64_dmem (x64_compare_args bias d arg)) (W64 (1498306 + bias)) 15 =
          APPEND x64_cmp_call r6`
    (X_CHOOSE_THEN `r6:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_compare_args; x64_saved_count; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[X64_DMEM_SET_REG] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_cmp_call; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_CMP_CALL; X64_CMP_CALL_TARGET; x64_interp_all;
                  x64_write_mem_all; X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `1498306 + 5 = 1498311` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1498311 + bias) + 1134969 = 2633280 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1498311 + bias) + 1134969 = (1498311 + 1134969) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[X64_DMEM_SET_REG] THEN
  SUBGOAL_THEN
    `x64_load 8 (x64_dmem (x64_compare_args bias d arg))
       (w64_sub (x64_regs (x64_compare_args bias d arg) RSP) (W64 8)) = SOME slotOld`
    SUBST1_TAC THENL
   [REWRITE_TAC[x64_compare_args; x64_saved_count; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[GSYM x64_call_sp] THEN REWRITE_TAC[GSYM x64_call_state] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_ASSUM ACCEPT_TAC);;

(* 9-step `setupPC = 1498273 + bias` -> `CALL strncmp@PLT` when `~x64_argc_lt_2` *)
let X64_MAIN_ARGV_REQUEST = prove
 (`!bias d arg slotOld Q.
     x64_argv_at (x64_dmem d) bias /\
     ~x64_argc_lt_2 (x64_regs d RDI) /\
     x64_load 8 (x64_dmem d) (w64_offset (x64_regs d RSI) 8) = SOME (U64 arg) /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     Q (MK_x64_state
          (x64_call_state (x64_compare_args bias (x64_argv_checked d) arg) (W64 (1498311 + bias)))
          (W64 (2633280 + bias))) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (x64_setup_pc bias))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\s:x64_state. s = MK_x64_state (x64_argv_checked d) (W64 (1498285 + bias))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_MAIN_ARGC_BRANCH THEN BETA_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `s1:x64_state` THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC X64_MAIN_COMPARE_CALL THEN
  MAP_EVERY EXISTS_TAC [`arg:word64`; `slotOld:num`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
   [REWRITE_TAC[x64_argv_checked; X64_DMEM_SET_FLAGS; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_argv_checked; X64_DMEM_SET_FLAGS; X64_DMEM_SET_REG;
                X64_REGS_SET_FLAGS; X64_REGS_SET_REG] THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_argv_checked; x64_call_sp; X64_DMEM_SET_FLAGS; X64_DMEM_SET_REG;
                X64_REGS_SET_FLAGS; X64_REGS_SET_REG; distinctness "reg16"] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* 16-step End-to-End `main` Entry Capstone:
   `mainPC = 1498256 + bias` -> 7-step prologue -> `setupPC = 1498273 + bias` ->
   9-step `argc`/`argv` check & `CALL strncmp@PLT` (`2633280 + bias`),
   preserving all 6 callee-saved stack slots at `sp+336..sp+376`, caller's
   return word at `sp+384`, pushed `strncmp` return address `1498311 + bias`
   at `sp`, and `"--jobs=\0"` at `3764 + bias`! *)
let X64_MAIN_ENTRY_TO_STRNCMP = prove
 (`!bias sp target d arg slotOld Q.
     2642696 + bias <= sp /\
     sp + 392 < WORD64_MOD /\
     x64_regs d RSP = W64 (sp + 384) /\
     ~x64_argc_lt_2 (x64_regs d RDI) /\
     x64_incoming_return sp (x64_dmem d) target /\
     x64_saves_writable (x64_dmem d) sp /\
     x64_bytes_at (x64_dmem d) (x64_main_pc bias) x64_main_prologue /\
     x64_argv_at (x64_dmem d) bias /\
     x64_jobs_at (x64_dmem d) bias /\
     x64_load 8 (x64_dmem d) (W64 sp) = SOME slotOld /\
     (!i. i < 8 ==> x64_outside_saves sp (w64_offset (x64_regs d RSI) (8 + i))) /\
     x64_load 8 (x64_dmem d) (w64_offset (x64_regs d RSI) 8) = SOME (U64 arg) /\
     (!out.
        x64_regs out RDI = arg /\
        x64_regs out RSI = W64 (3764 + bias) /\
        x64_regs out RDX = W64 7 /\
        x64_regs out R14 = x64_regs d RSI /\
        x64_regs out R15 = arg /\
        x64_regs out RBP = W64 (x64_lo32 (U64 (x64_regs d RDI))) /\
        x64_regs out RSP = W64 sp /\
        x64_load 8 (x64_dmem out) (W64 sp) = SOME (U64 (W64 (1498311 + bias))) /\
        x64_load 8 (x64_dmem out) (W64 (sp + 336)) = SOME (U64 (x64_regs d RBX)) /\
        x64_load 8 (x64_dmem out) (W64 (sp + 344)) = SOME (U64 (x64_regs d R12)) /\
        x64_load 8 (x64_dmem out) (W64 (sp + 352)) = SOME (U64 (x64_regs d R13)) /\
        x64_load 8 (x64_dmem out) (W64 (sp + 360)) = SOME (U64 (x64_regs d R14)) /\
        x64_load 8 (x64_dmem out) (W64 (sp + 368)) = SOME (U64 (x64_regs d R15)) /\
        x64_load 8 (x64_dmem out) (W64 (sp + 376)) = SOME (U64 (x64_regs d RBP)) /\
        x64_incoming_return sp (x64_dmem out) target /\
        x64_jobs_at (x64_dmem out) bias ==>
        Q (MK_x64_state out (W64 (2633280 + bias)))) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (x64_main_pc bias))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Stage 1: 7-step prologue lifted into x64_output_step *)
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC
    `\s. ?after.
       s = MK_x64_state after (x64_setup_pc bias) /\
       x64_regs after RSP = W64 (sp + 8) /\
       (!r. ~(r = RSP) ==> x64_regs after r = x64_regs d r) /\
       x64_load 8 (x64_dmem after) (W64 (sp + 336)) = SOME (U64 (x64_regs d RBX)) /\
       x64_load 8 (x64_dmem after) (W64 (sp + 344)) = SOME (U64 (x64_regs d R12)) /\
       x64_load 8 (x64_dmem after) (W64 (sp + 352)) = SOME (U64 (x64_regs d R13)) /\
       x64_load 8 (x64_dmem after) (W64 (sp + 360)) = SOME (U64 (x64_regs d R14)) /\
       x64_load 8 (x64_dmem after) (W64 (sp + 368)) = SOME (U64 (x64_regs d R15)) /\
       x64_load 8 (x64_dmem after) (W64 (sp + 376)) = SOME (U64 (x64_regs d RBP)) /\
       x64_incoming_return sp (x64_dmem after) target /\
       x64_retained_saves sp (x64_dmem d) (x64_dmem after)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_OUTPUT_TERMINATES_LIFT THEN
    MATCH_MP_TAC X64_NUMERIC_MAIN_PROLOGUE_EXEC THEN
    MAP_EVERY EXISTS_TAC [`sp:num`; `target:word64`] THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `after:x64_data` THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    BETA_TAC THEN EXISTS_TAC `after:x64_data` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s1:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (X_CHOOSE_THEN `after:x64_data`
    (CONJUNCTS_THEN2 SUBST1_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  (* Reusable retained_saves -> bytes_at below 2642696 *)
  SUBGOAL_THEN
    `!base_va xs.
       x64_bytes_at (x64_dmem d) (W64 (base_va + bias)) xs /\
       base_va + LENGTH xs <= 2642696 ==>
       x64_bytes_at (x64_dmem after) (W64 (base_va + bias)) xs`
    ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[X64_BYTES_AT_INDEX] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    X_GEN_TAC `ci:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
      `x64_dmem after (w64_offset (W64 (base_va + bias)) ci) =
       x64_dmem d (w64_offset (W64 (base_va + bias)) ci)` SUBST1_TAC THENL
     [MP_TAC (REWRITE_RULE[x64_retained_saves; x64_outside_saves]
        (ASSUME `x64_retained_saves sp (x64_dmem d) (x64_dmem after)`)) THEN
      DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `sn:num` THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      DISCH_THEN (fun heq ->
        MP_TAC (AP_TERM `U64` heq) THEN REWRITE_TAC[X64_W64_OFFSET_W64; U64_W64] THEN
        SUBGOAL_THEN `(base_va + bias) + ci < sp` ASSUME_TAC THENL
         [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
           [SUBGOAL_THEN `(base_va + bias) + ci = (base_va + ci) + bias` SUBST1_TAC THENL
             [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
              REWRITE_TAC[LT_ADD_RCANCEL] THEN MATCH_MP_TAC LTE_TRANS THEN
              EXISTS_TAC `base_va + LENGTH (xs:byte8 list)` THEN
              ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
            FIRST_ASSUM ACCEPT_TAC];
          ALL_TAC] THEN
        SUBGOAL_THEN `(base_va + bias) + ci < WORD64_MOD` ASSUME_TAC THENL
         [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 392` THEN ASM_REWRITE_TAC[LE_ADD]];
          ALL_TAC] THEN
        SUBGOAL_THEN `sn < WORD64_MOD` ASSUME_TAC THENL
         [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 384` THEN CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN
            ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
          ALL_TAC] THEN
        ASM_SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
        SUBGOAL_THEN `(base_va + bias) + ci < sn` MP_TAC THENL
         [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp + 336` THEN ASM_REWRITE_TAC[LE_ADD]];
          ASM_REWRITE_TAC[LT_REFL]]);
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_regs after RDI = x64_regs d RDI /\ x64_regs after RSI = x64_regs d RSI`
    (CONJUNCTS_THEN ASSUME_TAC) THENL
   [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[distinctness "reg16"]; ALL_TAC] THEN
  SUBGOAL_THEN `x64_call_sp after = W64 sp` ASSUME_TAC THENL
   [REWRITE_TAC[x64_call_sp] THEN ASM_REWRITE_TAC[X64_W64_SUB_8]; ALL_TAC] THEN
  (* Stage 2: 9-step argv check & CALL strncmp@PLT *)
  MATCH_MP_TAC X64_MAIN_ARGV_REQUEST THEN
  MAP_EVERY EXISTS_TAC [`arg:word64`; `slotOld:num`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_argv_at] THEN FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `x64_argv_at (x64_dmem d) bias` THEN REWRITE_TAC[x64_argv_at];
      REWRITE_TAC[X64_LEN_ARGV_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
      `x64_load 8 (x64_dmem after) (w64_offset (x64_regs d RSI) 8) =
       x64_load 8 (x64_dmem d) (w64_offset (x64_regs d RSI) 8)` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_LOAD_EXT THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[X64_W64_OFFSET_ADD] THEN
      MP_TAC (REWRITE_RULE[x64_retained_saves]
        (ASSUME `x64_retained_saves sp (x64_dmem d) (x64_dmem after)`)) THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `x64_load 8 (x64_dmem after) (W64 sp) = x64_load 8 (x64_dmem d) (W64 sp)`
      SUBST1_TAC THENL
     [MATCH_MP_TAC X64_LOAD_EXT THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC (REWRITE_RULE[x64_retained_saves; x64_outside_saves]
        (ASSUME `x64_retained_saves sp (x64_dmem d) (x64_dmem after)`)) THEN
      DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `sn:num` THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      DISCH_THEN (fun heq ->
        MP_TAC (AP_TERM `U64` heq) THEN REWRITE_TAC[X64_W64_OFFSET_W64; U64_W64] THEN
        SUBGOAL_THEN `sp + i < WORD64_MOD` ASSUME_TAC THENL
         [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN CONJ_TAC THENL
           [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 8` THEN
            ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
            FIRST_ASSUM ACCEPT_TAC];
          ALL_TAC] THEN
        SUBGOAL_THEN `sn < WORD64_MOD` ASSUME_TAC THENL
         [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 384` THEN CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN
            ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
          ALL_TAC] THEN
        ASM_SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
        SUBGOAL_THEN `sp + i < sn` MP_TAC THENL
         [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp + 336` THEN CONJ_TAC THENL
           [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 8` THEN
            ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
            FIRST_ASSUM ACCEPT_TAC];
          ASM_REWRITE_TAC[LT_REFL]]);
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* Discharge the final postcondition Q *)
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  let slot_preserve_sp_tac =
    SUBGOAL_THEN `sp + 8 <= sp + 336 /\ sp + 8 <= sp + 344 /\ sp + 8 <= sp + 352 /\
                  sp + 8 <= sp + 360 /\ sp + 8 <= sp + 368 /\ sp + 8 <= sp + 376 /\
                  sp + 8 <= sp + 384` (K ALL_TAC) in
  let _ = slot_preserve_sp_tac in
  let save_slot_tac off_tm =
    REWRITE_TAC[x64_call_state; x64_compare_args; x64_saved_count; x64_argv_checked;
                LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_MEM; X64_DMEM_SET_FLAGS; x64_call_sp;
                X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
      (mk_eq (mk_comb (`x64_load 8 (x64_store 8 (x64_dmem after) (W64 sp) (U64 (W64 (1498311 + bias))))`,
                       mk_comb (`W64`, off_tm)),
              mk_comb (`x64_load 8 (x64_dmem after)`, mk_comb (`W64`, off_tm))))
      SUBST1_TAC THENL
     [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL
       [REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
        MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 392` THEN CONJ_TAC THENL
         [REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
          FIRST_ASSUM ACCEPT_TAC]];
      FIRST_ASSUM ACCEPT_TAC] in
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_call_state; x64_compare_args; x64_saved_count; x64_argv_checked;
                LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM; distinctness "reg16"];
    REWRITE_TAC[x64_call_state; x64_compare_args; x64_saved_count; x64_argv_checked;
                LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM; distinctness "reg16"];
    REWRITE_TAC[x64_call_state; x64_compare_args; x64_saved_count; x64_argv_checked;
                LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM; distinctness "reg16"];
    REWRITE_TAC[x64_call_state; x64_compare_args; x64_saved_count; x64_argv_checked;
                LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_call_state; x64_compare_args; x64_saved_count; x64_argv_checked;
                LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM; distinctness "reg16"];
    REWRITE_TAC[x64_call_state; x64_compare_args; x64_saved_count; x64_argv_checked;
                LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[x64_call_state; x64_compare_args; x64_saved_count; x64_argv_checked;
                LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM; X64_REGS_SET_FLAGS; x64_call_sp;
                distinctness "reg16"] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_call_state; x64_compare_args; x64_saved_count; x64_argv_checked;
                LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_MEM; X64_DMEM_SET_FLAGS; x64_call_sp;
                X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN
    ASM_REWRITE_TAC[X64_LOAD_STORE_WORD];
    save_slot_tac `sp + 336`;
    save_slot_tac `sp + 344`;
    save_slot_tac `sp + 352`;
    save_slot_tac `sp + 360`;
    save_slot_tac `sp + 368`;
    save_slot_tac `sp + 376`;
    REWRITE_TAC[x64_incoming_return] THEN
    REWRITE_TAC[x64_call_state; x64_compare_args; x64_saved_count; x64_argv_checked;
                LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_MEM; X64_DMEM_SET_FLAGS; x64_call_sp;
                X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
      `x64_load 8 (x64_store 8 (x64_dmem after) (W64 sp) (U64 (W64 (1498311 + bias)))) (W64 (sp + 384)) =
       x64_load 8 (x64_dmem after) (W64 (sp + 384))` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_STORE_PRESERVES_LOAD8_ABOVE THEN CONJ_TAC THENL
       [REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
        FIRST_ASSUM ACCEPT_TAC];
      UNDISCH_TAC `x64_incoming_return sp (x64_dmem after) target` THEN
      REWRITE_TAC[x64_incoming_return]];
    REWRITE_TAC[x64_jobs_at; x64_call_state; x64_compare_args; x64_saved_count; x64_argv_checked;
                LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_MEM; X64_DMEM_SET_FLAGS; x64_call_sp;
                X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [UNDISCH_TAC `x64_jobs_at (x64_dmem d) bias` THEN REWRITE_TAC[x64_jobs_at];
        REWRITE_TAC[X64_LEN_JOBS_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
      REWRITE_TAC[X64_LEN_JOBS_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV]]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_numeric_main_prologue_theorems =
 [ "X64_LEN_PUSH_RBP", X64_LEN_PUSH_RBP;
   "X64_LEN_PUSH_R15", X64_LEN_PUSH_R15;
   "X64_LEN_PUSH_R14", X64_LEN_PUSH_R14;
   "X64_LEN_PUSH_R13", X64_LEN_PUSH_R13;
   "X64_LEN_PUSH_R12", X64_LEN_PUSH_R12;
   "X64_LEN_PUSH_RBX", X64_LEN_PUSH_RBX;
   "X64_LEN_RESERVE_FRAME", X64_LEN_RESERVE_FRAME;
   "X64_LEN_MAIN_PROLOGUE", X64_LEN_MAIN_PROLOGUE;
   "X64_DECODE_PUSH_RBP", X64_DECODE_PUSH_RBP;
   "X64_DECODE_PUSH_R15", X64_DECODE_PUSH_R15;
   "X64_DECODE_PUSH_R14", X64_DECODE_PUSH_R14;
   "X64_DECODE_PUSH_R13", X64_DECODE_PUSH_R13;
   "X64_DECODE_PUSH_R12", X64_DECODE_PUSH_R12;
   "X64_DECODE_PUSH_RBX", X64_DECODE_PUSH_RBX;
   "X64_DECODE_RESERVE_FRAME", X64_DECODE_RESERVE_FRAME;
   "X64_W64_SUB_ADD_CANCEL", X64_W64_SUB_ADD_CANCEL;
   "X64_W64_SUB_328", X64_W64_SUB_328;
   "X64_STORE_PRESERVES_LOAD8_ABOVE", X64_STORE_PRESERVES_LOAD8_ABOVE;
   "X64_STORE_PRESERVES_RETAINED_SAVES", X64_STORE_PRESERVES_RETAINED_SAVES;
   "X64_STORE_PRESERVES_SAVES_WRITABLE", X64_STORE_PRESERVES_SAVES_WRITABLE;
   "X64_DMEM_SET_MEM", X64_DMEM_SET_MEM;
   "X64_REGS_SET_MEM", X64_REGS_SET_MEM;
   "X64_NUMERIC_PUSH_STEP", X64_NUMERIC_PUSH_STEP;
   "X64_NUMERIC_RESERVE_STEP", X64_NUMERIC_RESERVE_STEP;
   "X64_PROLOGUE_PUSH_PRESERVES_BYTES", X64_PROLOGUE_PUSH_PRESERVES_BYTES;
   "X64_SAVES_WRITABLE_SLOT", X64_SAVES_WRITABLE_SLOT;
   "X64_NUMERIC_MAIN_PROLOGUE_EXEC", X64_NUMERIC_MAIN_PROLOGUE_EXEC;
   "X64_ELF_EMBEDDED_MAIN_PROLOGUE", X64_ELF_EMBEDDED_MAIN_PROLOGUE;
   "X64_HIGHER_LOADED", X64_HIGHER_LOADED;
   "X64_RETAINED_RETURN", X64_RETAINED_RETURN;
   "X64_STORE_BELOW_RETURN", X64_STORE_BELOW_RETURN;
   "X64_RESTORE_RETURN", X64_RESTORE_RETURN;
   "X64_LEN_ARGV_TEXT", X64_LEN_ARGV_TEXT;
   "X64_LEN_JOBS_TEXT", X64_LEN_JOBS_TEXT;
   "X64_ARGV_SLICES", X64_ARGV_SLICES;
   "X64_ELF_EMBEDDED_ARGV_TEXT", X64_ELF_EMBEDDED_ARGV_TEXT;
   "X64_DECODE_SAVE_ARGV", X64_DECODE_SAVE_ARGV;
   "X64_DECODE_NUM_CHECK_ARGC_NONE", X64_DECODE_NUM_CHECK_ARGC_NONE;
   "X64_DECODE_EXTRA_CHECK_ARGC", X64_DECODE_EXTRA_CHECK_ARGC;
   "X64_JL_USAGE_TARGET", X64_JL_USAGE_TARGET;
   "X64_DECODE_JL_USAGE", X64_DECODE_JL_USAGE;
   "X64_DECODE_SAVE_ARGC", X64_DECODE_SAVE_ARGC;
   "X64_DECODE_FIRST_ARG", X64_DECODE_FIRST_ARG;
   "X64_DECODE_NUM_OPTION_PTR_NONE", X64_DECODE_NUM_OPTION_PTR_NONE;
   "X64_DECODE_EXTRA_OPTION_PTR", X64_DECODE_EXTRA_OPTION_PTR;
   "X64_DECODE_NUM_OPTION_LEN_NONE", X64_DECODE_NUM_OPTION_LEN_NONE;
   "X64_DECODE_EXTRA_OPTION_LEN", X64_DECODE_EXTRA_OPTION_LEN;
   "X64_DECODE_PASS_ARG", X64_DECODE_PASS_ARG;
   "X64_CMP_CALL_TARGET", X64_CMP_CALL_TARGET;
   "X64_DECODE_CMP_CALL", X64_DECODE_CMP_CALL;
   "X64_SIGNED_ARGC_LT_2", X64_SIGNED_ARGC_LT_2;
   "X64_MAIN_ARGC_BRANCH", X64_MAIN_ARGC_BRANCH;
   "X64_MAIN_COMPARE_CALL", X64_MAIN_COMPARE_CALL;
   "X64_MAIN_ARGV_REQUEST", X64_MAIN_ARGV_REQUEST;
   "X64_MAIN_ENTRY_TO_STRNCMP", X64_MAIN_ENTRY_TO_STRNCMP ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 numeric main prologue theorem: " ^ name);
      Printf.printf "[X64 NUMERIC MAIN PROLOGUE VERIFIED] %s\n%!" name)
    x64_numeric_main_prologue_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_numeric_main_prologue";;
