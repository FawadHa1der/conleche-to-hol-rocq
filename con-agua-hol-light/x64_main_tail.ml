(* ========================================================================= *)
(* x64_main_tail.ml: Faithful HOL Light port of `X64MainTail.v` and the      *)
(* `AguaLELFVerdict.main_tail_status` / `main_guard_status` caller tail:     *)
(*   1. Fixed-width 64-bit stack arithmetic (`ADD RSP, 328`, `+8` pop step,  *)
(*      `-8` print-guard push step).                                         *)
(*   2. General bounded step lemmas for `ADD r, imm`, `POP r`, and `JMP`.    *)
(*   3. Complete 10-step `main` continuation (`MOV RDI, RAX; MOV RSI, RDX;   *)
(*      ADD RSP, 328; POP RBX; POP R12; POP R13; POP R14; POP R15; POP RBP;  *)
(*      JMP print_verdict`) restoring all 6 System V callee-saved registers  *)
(*      from the stack save area and advancing `RSP` from `sp+8` to `sp+384`.*)
(*   4. 15-step (`10 + 5`) composition with `X64_PRINT_GUARD_BOUNDED_5`.     *)
(*   5. `SUC (k + 15)`-step end-to-end bounded theorem from `CALL` through   *)
(*      checker return, 10-step `main` tail, and 5-step `print_verdict`      *)
(*      guard into `PENDING_REGISTER_ACCEPT` and `PENDING_EXACT_PROCESS_STATUS`. *)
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
open Agua_pending_driver;;
open X64_caller_verdict;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Modular 64-bit stack pointer arithmetic                           *)
(* ------------------------------------------------------------------------- *)
let W64_ADD_W64 = prove
 (`!a b. w64_add (W64 a) (W64 b) = W64 (a + b)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[w64_add; U64_W64; W64_ADD_MOD_L; W64_ADD_MOD_R]);;

let X64_MAIN_TAIL_ADJUST_SP = prove
 (`!sp. w64_add (W64 (sp + 8)) (W64 328) = W64 (sp + 336)`,
  GEN_TAC THEN REWRITE_TAC[W64_ADD_W64; GSYM ADD_ASSOC] THEN
  SUBGOAL_THEN `8 + 328 = 336` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; REFL_TAC]);;

let X64_MAIN_TAIL_ADD8 = prove
 (`!k. w64_add (W64 k) (W64 8) = W64 (k + 8)`,
  GEN_TAC THEN REWRITE_TAC[W64_ADD_W64]);;

let X64_MAIN_TAIL_PUSH_SP = prove
 (`!sp. w64_sub (W64 (sp + 384)) (W64 8) = W64 (sp + 376)`,
  GEN_TAC THEN
  SUBGOAL_THEN `W64 (sp + 384) = w64_add (W64 (sp + 376)) (W64 8)` SUBST1_TAC THENL
   [REWRITE_TAC[W64_ADD_W64; GSYM ADD_ASSOC] THEN
    SUBGOAL_THEN `376 + 8 = 384` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; REFL_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[w64_sub; w64_add; U64_W64; W64_ADD_MOD_L; W64_ADD_MOD_R] THEN
  SUBGOAL_THEN `((sp + 376) + 8) + (WORD64_MOD - 8 MOD WORD64_MOD) =
                WORD64_MOD + (sp + 376)` SUBST1_TAC THENL
   [SUBGOAL_THEN `((sp + 376) + 8) + (WORD64_MOD - 8 MOD WORD64_MOD) =
                  (sp + 376) + (8 + (WORD64_MOD - 8 MOD WORD64_MOD))` SUBST1_TAC THENL
     [MATCH_ACCEPT_TAC (GSYM ADD_ASSOC); ALL_TAC] THEN
    SUBGOAL_THEN `8 + (WORD64_MOD - 8 MOD WORD64_MOD) = WORD64_MOD` SUBST1_TAC THENL
     [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_ACCEPT_TAC ADD_SYM];
    REWRITE_TAC[W64_EQ_IFF; U64_W64; MOD_ADD_SELF_L]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: General bounded step lemmas (`ADD r, imm`, `POP r`, `JMP`)        *)
(* ------------------------------------------------------------------------- *)
let X64_WITHIN_ADD_RI = prove
 (`!exe Q k d pc npc dst imm.
     x64_fetch exe pc = SOME (XBin XAdd (XReg dst) (XImm imm), npc) /\
     x64_within exe Q k
       (MK_x64_state
          (x64_set_reg
             (x64_set_flags d
                (x64_add_flags imm (x64_regs d dst) (w64_add (x64_regs d dst) imm)))
             dst (w64_add (x64_regs d dst) imm))
          npc) ==>
     x64_within exe Q (SUC k) (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_within] THEN DISJ2_TAC THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
    x64_read_op_all; X64_READ_REG64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_WRITE_REG64] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[]);;

let X64_WITHIN_POP_R = prove
 (`!exe Q k d pc npc dst v.
     x64_fetch exe pc = SOME (XPop (XReg dst), npc) /\
     x64_load 8 (x64_dmem d) (x64_regs d RSP) = SOME v /\
     x64_within exe Q k
       (MK_x64_state
          (x64_set_reg
             (x64_set_reg d RSP (w64_add (x64_regs d RSP) (W64 8)))
             dst (W64 v))
          npc) ==>
     x64_within exe Q (SUC k) (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_within] THEN DISJ2_TAC THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
    LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[x64_read_mem_all] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_WRITE_REG64] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[]);;

let X64_WITHIN_JMP = prove
 (`!exe Q k d pc npc tgt.
     x64_fetch exe pc = SOME (XJump tgt, npc) /\
     x64_within exe Q k (MK_x64_state d (x64_labels exe tgt)) ==>
     x64_within exe Q (SUC k) (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_within] THEN DISJ2_TAC THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: Complete 10-step `main` continuation (`X64MainTail.tail_run`)     *)
(* ------------------------------------------------------------------------- *)
let x64_main_tail_saves = new_definition
 `x64_main_tail_saves m sp v_rbx v_r12 v_r13 v_r14 v_r15 v_rbp <=>
    x64_load 8 m (W64 (sp + 336)) = SOME v_rbx /\
    x64_load 8 m (W64 (sp + 344)) = SOME v_r12 /\
    x64_load 8 m (W64 (sp + 352)) = SOME v_r13 /\
    x64_load 8 m (W64 (sp + 360)) = SOME v_r14 /\
    x64_load 8 m (W64 (sp + 368)) = SOME v_r15 /\
    x64_load 8 m (W64 (sp + 376)) = SOME v_rbp`;;

let x64_main_tail_code = new_definition
 `x64_main_tail_code exe p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 print_lbl <=>
    x64_fetch exe p0 = SOME (XMov64 (XReg RDI) (XRM (XReg RAX)), p1) /\
    x64_fetch exe p1 = SOME (XMov64 (XReg RSI) (XRM (XReg RDX)), p2) /\
    x64_fetch exe p2 = SOME (XBin XAdd (XReg RSP) (XImm (W64 328)), p3) /\
    x64_fetch exe p3 = SOME (XPop (XReg RBX), p4) /\
    x64_fetch exe p4 = SOME (XPop (XReg R12), p5) /\
    x64_fetch exe p5 = SOME (XPop (XReg R13), p6) /\
    x64_fetch exe p6 = SOME (XPop (XReg R14), p7) /\
    x64_fetch exe p7 = SOME (XPop (XReg R15), p8) /\
    x64_fetch exe p8 = SOME (XPop (XReg RBP), p9) /\
    x64_fetch exe p9 = SOME (XJump print_lbl, p10)`;;

let x64_saved_restored = new_definition
 `x64_saved_restored v_rbx v_r12 v_r13 v_r14 v_r15 v_rbp (d:x64_data) <=>
    x64_regs d RBX = W64 v_rbx /\
    x64_regs d R12 = W64 v_r12 /\
    x64_regs d R13 = W64 v_r13 /\
    x64_regs d R14 = W64 v_r14 /\
    x64_regs d R15 = W64 v_r15 /\
    x64_regs d RBP = W64 v_rbp`;;

let X64_MAIN_TAIL_POP_STEP = prove
 (`!exe Q k d pc npc dst sp_n v.
     x64_fetch exe pc = SOME (XPop (XReg dst), npc) /\
     x64_regs d RSP = W64 sp_n /\
     x64_load 8 (x64_dmem d) (W64 sp_n) = SOME v /\
     x64_within exe Q k
       (MK_x64_state
          (x64_set_reg (x64_set_reg d RSP (W64 (sp_n + 8))) dst (W64 v))
          npc) ==>
     x64_within exe Q (SUC k) (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC X64_WITHIN_POP_R THEN
  MAP_EVERY EXISTS_TAC [`npc:word64`; `dst:reg16`; `v:num`] THEN
  ASM_REWRITE_TAC[X64_MAIN_TAIL_ADD8]);;

let X64_MAIN_TAIL_BOUNDED_10 = prove
 (`!exe d sp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 print_lbl
    v_rbx v_r12 v_r13 v_r14 v_r15 v_rbp.
     x64_main_tail_code exe p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 print_lbl /\
     x64_regs d RSP = W64 (sp + 8) /\
     x64_main_tail_saves (x64_dmem d) sp v_rbx v_r12 v_r13 v_r14 v_r15 v_rbp ==>
     x64_within exe
       (\s. x64_pc s = x64_labels exe print_lbl /\
            x64_dmem (x64_machine s) = x64_dmem d /\
            x64_regs (x64_machine s) RSP = W64 (sp + 384) /\
            x64_regs (x64_machine s) RDI = x64_regs d RAX /\
            x64_regs (x64_machine s) RSI = x64_regs d RDX /\
            x64_saved_restored v_rbx v_r12 v_r13 v_r14 v_r15 v_rbp (x64_machine s))
       10 (MK_x64_state d p0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_main_tail_code; x64_main_tail_saves] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `10 = SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC 0)))))))))`
    SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  (* Step 1: MOV RDI, RAX *)
  MATCH_MP_TAC X64_WITHIN_MOV_RR THEN
  MAP_EVERY EXISTS_TAC [`p1:word64`; `RDI`; `RAX`] THEN
  ASM_REWRITE_TAC[] THEN
  (* Step 2: MOV RSI, RDX *)
  MATCH_MP_TAC X64_WITHIN_MOV_RR THEN
  MAP_EVERY EXISTS_TAC [`p2:word64`; `RSI`; `RDX`] THEN
  ASM_REWRITE_TAC[] THEN
  (* Step 3: ADD RSP, 328 *)
  MATCH_MP_TAC X64_WITHIN_ADD_RI THEN
  MAP_EVERY EXISTS_TAC [`p3:word64`; `RSP`; `W64 328`] THEN
  ASM_REWRITE_TAC[] THEN
  (* Step 4: POP RBX at sp+336 *)
  MATCH_MP_TAC X64_MAIN_TAIL_POP_STEP THEN
  MAP_EVERY EXISTS_TAC [`p4:word64`; `RBX`; `sp + 336`; `v_rbx:num`] THEN
  ASM_REWRITE_TAC[x64_regs; x64_dmem; x64_set_reg; x64_set_flags; put_reg;
    distinctness "reg16"; X64_MAIN_TAIL_ADJUST_SP] THEN
  (* Step 5: POP R12 at sp+344 *)
  MATCH_MP_TAC X64_MAIN_TAIL_POP_STEP THEN
  MAP_EVERY EXISTS_TAC [`p5:word64`; `R12`; `sp + 344`; `v_r12:num`] THEN
  SUBGOAL_THEN `(sp + 336) + 8 = sp + 344` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN SUBGOAL_THEN `336 + 8 = 344` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; REFL_TAC]; ALL_TAC] THEN
  ASM_REWRITE_TAC[x64_regs; x64_dmem; x64_set_reg; x64_set_flags; put_reg;
    distinctness "reg16"] THEN
  (* Step 6: POP R13 at sp+352 *)
  MATCH_MP_TAC X64_MAIN_TAIL_POP_STEP THEN
  MAP_EVERY EXISTS_TAC [`p6:word64`; `R13`; `sp + 352`; `v_r13:num`] THEN
  SUBGOAL_THEN `(sp + 344) + 8 = sp + 352` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN SUBGOAL_THEN `344 + 8 = 352` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; REFL_TAC]; ALL_TAC] THEN
  ASM_REWRITE_TAC[x64_regs; x64_dmem; x64_set_reg; x64_set_flags; put_reg;
    distinctness "reg16"] THEN
  (* Step 7: POP R14 at sp+360 *)
  MATCH_MP_TAC X64_MAIN_TAIL_POP_STEP THEN
  MAP_EVERY EXISTS_TAC [`p7:word64`; `R14`; `sp + 360`; `v_r14:num`] THEN
  SUBGOAL_THEN `(sp + 352) + 8 = sp + 360` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN SUBGOAL_THEN `352 + 8 = 360` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; REFL_TAC]; ALL_TAC] THEN
  ASM_REWRITE_TAC[x64_regs; x64_dmem; x64_set_reg; x64_set_flags; put_reg;
    distinctness "reg16"] THEN
  (* Step 8: POP R15 at sp+368 *)
  MATCH_MP_TAC X64_MAIN_TAIL_POP_STEP THEN
  MAP_EVERY EXISTS_TAC [`p8:word64`; `R15`; `sp + 368`; `v_r15:num`] THEN
  SUBGOAL_THEN `(sp + 360) + 8 = sp + 368` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN SUBGOAL_THEN `360 + 8 = 368` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; REFL_TAC]; ALL_TAC] THEN
  ASM_REWRITE_TAC[x64_regs; x64_dmem; x64_set_reg; x64_set_flags; put_reg;
    distinctness "reg16"] THEN
  (* Step 9: POP RBP at sp+376 *)
  MATCH_MP_TAC X64_MAIN_TAIL_POP_STEP THEN
  MAP_EVERY EXISTS_TAC [`p9:word64`; `RBP`; `sp + 376`; `v_rbp:num`] THEN
  SUBGOAL_THEN `(sp + 368) + 8 = sp + 376` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN SUBGOAL_THEN `368 + 8 = 376` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; REFL_TAC]; ALL_TAC] THEN
  ASM_REWRITE_TAC[x64_regs; x64_dmem; x64_set_reg; x64_set_flags; put_reg;
    distinctness "reg16"] THEN
  (* Step 10: JMP print_lbl *)
  MATCH_MP_TAC X64_WITHIN_JMP THEN
  MAP_EVERY EXISTS_TAC [`p10:word64`; `print_lbl:num list`] THEN
  ASM_REWRITE_TAC[x64_within] THEN BETA_TAC THEN
  SUBGOAL_THEN `(sp + 376) + 8 = sp + 384` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN SUBGOAL_THEN `376 + 8 = 384` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; REFL_TAC]; ALL_TAC] THEN
  REWRITE_TAC[x64_pc; x64_machine; x64_saved_restored; x64_regs; x64_dmem;
    x64_set_reg; x64_set_flags; put_reg; distinctness "reg16"]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: 15-step (`10 + 5`) `main` tail + `print_verdict` guard            *)
(* ------------------------------------------------------------------------- *)
let x64_print_guard_code = new_definition
 `x64_print_guard_code exe p0 p1 p2 p3 p4 p5 accept_lbl <=>
    x64_fetch exe p0 = SOME (XPush (XRM (XReg RAX)), p1) /\
    x64_fetch exe p1 = SOME (XMov64 (XReg RAX) (XImm CHECKER_ACCEPT), p2) /\
    x64_fetch exe p2 = SOME (XBin XXor (XReg RAX) (XRM (XReg RDI)), p3) /\
    x64_fetch exe p3 = SOME (XBin XOr  (XReg RAX) (XRM (XReg RSI)), p4) /\
    x64_fetch exe p4 = SOME (XJumpIf CE accept_lbl, p5) /\
    ~(x64_labels exe accept_lbl = p5)`;;

let X64_MAIN_TAIL_GUARD_BOUNDED_15 = prove
 (`!exe d sp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 print_lbl
    p_pr1 p_pr2 p_pr3 p_pr4 p_pr5 accept_lbl
    v_rbx v_r12 v_r13 v_r14 v_r15 v_rbp.
     x64_main_tail_code exe p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 print_lbl /\
     x64_print_guard_code exe (x64_labels exe print_lbl) p_pr1 p_pr2 p_pr3 p_pr4 p_pr5 accept_lbl /\
     x64_regs d RSP = W64 (sp + 8) /\
     x64_main_tail_saves (x64_dmem d) sp v_rbx v_r12 v_r13 v_r14 v_r15 v_rbp ==>
     x64_within exe
       (\s. (x64_pc s = x64_labels exe accept_lbl <=>
             x64_regs d RAX = CHECKER_ACCEPT /\ x64_regs d RDX = W64 0) /\
            (~(x64_pc s = x64_labels exe accept_lbl) ==> x64_pc s = p_pr5) /\
            x64_regs (x64_machine s) RSP = W64 (sp + 376))
       15 (MK_x64_state d p0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `15 = 10 + 5` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC X64_WITHIN_ADD THEN
  EXISTS_TAC
    `\s. x64_pc s = x64_labels exe print_lbl /\
         x64_dmem (x64_machine s) = x64_dmem d /\
         x64_regs (x64_machine s) RSP = W64 (sp + 384) /\
         x64_regs (x64_machine s) RDI = x64_regs d RAX /\
         x64_regs (x64_machine s) RSI = x64_regs d RDX /\
         x64_saved_restored v_rbx v_r12 v_r13 v_r14 v_r15 v_rbp (x64_machine s)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_MAIN_TAIL_BOUNDED_10 THEN
    MAP_EVERY EXISTS_TAC
      [`p1:word64`; `p2:word64`; `p3:word64`; `p4:word64`; `p5:word64`;
       `p6:word64`; `p7:word64`; `p8:word64`; `p9:word64`; `p10:word64`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `st:x64_state` THEN BETA_TAC THEN
  MP_TAC (ISPEC `st:x64_state` (cases "x64_state")) THEN
  DISCH_THEN (X_CHOOSE_THEN `d1:x64_data` (X_CHOOSE_THEN `pc1:word64` SUBST1_TAC)) THEN
  REWRITE_TAC[x64_pc; x64_machine] THEN
  DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `x64_call_sp d1 = W64 (sp + 376)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[x64_call_sp; X64_MAIN_TAIL_PUSH_SP]; ALL_TAC] THEN
  SUBGOAL_THEN `x64_load 8 (x64_dmem d1) (x64_call_sp d1) = SOME v_rbp` ASSUME_TAC THENL
   [MP_TAC (ASSUME `x64_main_tail_saves (x64_dmem d) sp v_rbx v_r12 v_r13 v_r14 v_r15 v_rbp`) THEN
    REWRITE_TAC[x64_main_tail_saves] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_WITHIN_WEAKEN THEN
  EXISTS_TAC
    `\s. (x64_pc s = x64_labels exe accept_lbl <=>
          x64_regs d1 RDI = CHECKER_ACCEPT /\ x64_regs d1 RSI = W64 0) /\
         (~(x64_pc s = x64_labels exe accept_lbl) ==> x64_pc s = p_pr5) /\
         x64_regs (x64_machine s) RSP = x64_call_sp d1` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_PRINT_GUARD_BOUNDED_5 THEN
    MAP_EVERY EXISTS_TAC
      [`p_pr1:word64`; `p_pr2:word64`; `p_pr3:word64`; `p_pr4:word64`; `v_rbp:num`] THEN
    MP_TAC (ASSUME `x64_print_guard_code exe (x64_labels exe print_lbl) p_pr1 p_pr2 p_pr3 p_pr4 p_pr5 accept_lbl`) THEN
    REWRITE_TAC[x64_print_guard_code] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `br:x64_state` THEN BETA_TAC THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: End-to-End `SUC (k + 15)`-Step Caller -> Checker -> Main Tail ->  *)
(* Print Guard -> Pending Driver Verdict & Exact Process Status              *)
(* ------------------------------------------------------------------------- *)
let X64_MAIN_END_TO_END_TAIL_GUARD = prove
 (`!exe k d sp p_call p_ret p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
    checker_lbl print_lbl p_pr1 p_pr2 p_pr3 p_pr4 p_pr5 accept_lbl old_call
    v_rbx v_r12 v_r13 v_r14 v_r15 v_rbp
    phase_a phase_b installed pending_pred pending_run.
     x64_fetch exe p_call = SOME (XCall checker_lbl, p_ret) /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME old_call /\
     x64_main_tail_code exe p_ret p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 print_lbl /\
     x64_print_guard_code exe (x64_labels exe print_lbl) p_pr1 p_pr2 p_pr3 p_pr4 p_pr5 accept_lbl /\
     pending_phase_a_classified phase_a installed pending_pred /\
     pending_phase_b_spec phase_b pending_pred pending_run /\
     x64_within exe
       (\s. x64_pc s = p_ret /\
            x64_regs (x64_machine s) RSP = W64 (sp + 8) /\
            x64_main_tail_saves (x64_dmem (x64_machine s)) sp v_rbx v_r12 v_r13 v_r14 v_r15 v_rbp /\
            l_source_reply (l_driver_result phase_a phase_b) (x64_machine s))
       k (MK_x64_state (x64_call_state d p_ret) (x64_labels exe checker_lbl)) ==>
     x64_within exe
       (\s. ?final.
            l_source_reply (l_driver_result phase_a phase_b) final /\
            (x64_pc s = x64_labels exe accept_lbl <=>
             ~(x64_regs final RDX = W64 1) /\
             completed_pending phase_a installed pending_pred pending_run) /\
            (~(x64_pc s = x64_labels exe accept_lbl) ==> x64_pc s = p_pr5) /\
            x64_regs (x64_machine s) RSP = W64 (sp + 376))
       (SUC (k + 15)) (MK_x64_state d p_call)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC X64_WITHIN_CALL THEN
  MAP_EVERY EXISTS_TAC [`p_ret:word64`; `checker_lbl:num list`; `old_call:num`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC X64_WITHIN_ADD THEN
  EXISTS_TAC
    `\s. x64_pc s = p_ret /\
         x64_regs (x64_machine s) RSP = W64 (sp + 8) /\
         x64_main_tail_saves (x64_dmem (x64_machine s)) sp v_rbx v_r12 v_r13 v_r14 v_r15 v_rbp /\
         l_source_reply (l_driver_result phase_a phase_b) (x64_machine s)` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `st:x64_state` THEN BETA_TAC THEN
  MP_TAC (ISPEC `st:x64_state` (cases "x64_state")) THEN
  DISCH_THEN (X_CHOOSE_THEN `final:x64_data` (X_CHOOSE_THEN `pc_ret:word64` SUBST1_TAC)) THEN
  REWRITE_TAC[x64_pc; x64_machine] THEN
  DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC X64_WITHIN_WEAKEN THEN
  EXISTS_TAC
    `\s. (x64_pc s = x64_labels exe accept_lbl <=>
          x64_regs final RAX = CHECKER_ACCEPT /\ x64_regs final RDX = W64 0) /\
         (~(x64_pc s = x64_labels exe accept_lbl) ==> x64_pc s = p_pr5) /\
         x64_regs (x64_machine s) RSP = W64 (sp + 376)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_MAIN_TAIL_GUARD_BOUNDED_15 THEN
    MAP_EVERY EXISTS_TAC
      [`p1:word64`; `p2:word64`; `p3:word64`; `p4:word64`; `p5:word64`;
       `p6:word64`; `p7:word64`; `p8:word64`; `p9:word64`; `p10:word64`;
       `print_lbl:num list`; `p_pr1:word64`; `p_pr2:word64`; `p_pr3:word64`; `p_pr4:word64`;
       `v_rbx:num`; `v_r12:num`; `v_r13:num`; `v_r14:num`; `v_r15:num`; `v_rbp:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `br:x64_state` THEN BETA_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `final:x64_data` THEN
  SUBGOAL_THEN
    `(x64_regs final RDX = W64 0 /\ x64_regs final RAX = CHECKER_ACCEPT) <=>
     (~(x64_regs final RDX = W64 1) /\
      completed_pending phase_a installed pending_pred pending_run)`
    (fun h -> REWRITE_TAC[GSYM h]) THENL
   [MATCH_MP_TAC PENDING_REGISTER_ACCEPT THEN
    EXISTS_TAC `phase_b:word64->l_mem->(word64 list # l_mem) l_result` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[] THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

let X64_MAIN_END_TO_END_STATUS = prove
 (`!exe k d sp p_call p_ret p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
    checker_lbl print_lbl p_pr1 p_pr2 p_pr3 p_pr4 p_pr5 accept_lbl old_call
    v_rbx v_r12 v_r13 v_r14 v_r15 v_rbp
    phase_a phase_b installed pending_pred pending_run failing_item.
     x64_fetch exe p_call = SOME (XCall checker_lbl, p_ret) /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME old_call /\
     x64_main_tail_code exe p_ret p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 print_lbl /\
     x64_print_guard_code exe (x64_labels exe print_lbl) p_pr1 p_pr2 p_pr3 p_pr4 p_pr5 accept_lbl /\
     pending_phase_a_classified phase_a installed pending_pred /\
     pending_phase_b_spec phase_b pending_pred pending_run /\
     x64_within exe
       (\s. x64_pc s = p_ret /\
            x64_regs (x64_machine s) RSP = W64 (sp + 8) /\
            x64_main_tail_saves (x64_dmem (x64_machine s)) sp v_rbx v_r12 v_r13 v_r14 v_r15 v_rbp /\
            status_phase_obs pinned_reason_tags phase_a phase_b failing_item (x64_machine s))
       k (MK_x64_state (x64_call_state d p_ret) (x64_labels exe checker_lbl)) ==>
     x64_within exe
       (\s. ?final.
            status_phase_obs pinned_reason_tags phase_a phase_b failing_item final /\
            exact_process_status phase_a failing_item
              (completed_pending phase_a installed pending_pred pending_run) final /\
            (x64_pc s = x64_labels exe accept_lbl <=>
             ~(x64_regs final RDX = W64 1) /\
             completed_pending phase_a installed pending_pred pending_run) /\
            (~(x64_pc s = x64_labels exe accept_lbl) ==> x64_pc s = p_pr5) /\
            x64_regs (x64_machine s) RSP = W64 (sp + 376))
       (SUC (k + 15)) (MK_x64_state d p_call)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC X64_WITHIN_CALL THEN
  MAP_EVERY EXISTS_TAC [`p_ret:word64`; `checker_lbl:num list`; `old_call:num`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC X64_WITHIN_ADD THEN
  EXISTS_TAC
    `\s. x64_pc s = p_ret /\
         x64_regs (x64_machine s) RSP = W64 (sp + 8) /\
         x64_main_tail_saves (x64_dmem (x64_machine s)) sp v_rbx v_r12 v_r13 v_r14 v_r15 v_rbp /\
         status_phase_obs pinned_reason_tags phase_a phase_b failing_item (x64_machine s)` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `st:x64_state` THEN BETA_TAC THEN
  MP_TAC (ISPEC `st:x64_state` (cases "x64_state")) THEN
  DISCH_THEN (X_CHOOSE_THEN `final:x64_data` (X_CHOOSE_THEN `pc_ret:word64` SUBST1_TAC)) THEN
  REWRITE_TAC[x64_pc; x64_machine] THEN
  DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `l_source_reply (l_driver_result phase_a phase_b) final` ASSUME_TAC THENL
   [MP_TAC (ASSUME `status_phase_obs pinned_reason_tags phase_a phase_b failing_item final`) THEN
    REWRITE_TAC[status_phase_obs] THEN REPEAT STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC X64_WITHIN_WEAKEN THEN
  EXISTS_TAC
    `\s. (x64_pc s = x64_labels exe accept_lbl <=>
          x64_regs final RAX = CHECKER_ACCEPT /\ x64_regs final RDX = W64 0) /\
         (~(x64_pc s = x64_labels exe accept_lbl) ==> x64_pc s = p_pr5) /\
         x64_regs (x64_machine s) RSP = W64 (sp + 376)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_MAIN_TAIL_GUARD_BOUNDED_15 THEN
    MAP_EVERY EXISTS_TAC
      [`p1:word64`; `p2:word64`; `p3:word64`; `p4:word64`; `p5:word64`;
       `p6:word64`; `p7:word64`; `p8:word64`; `p9:word64`; `p10:word64`;
       `print_lbl:num list`; `p_pr1:word64`; `p_pr2:word64`; `p_pr3:word64`; `p_pr4:word64`;
       `v_rbx:num`; `v_r12:num`; `v_r13:num`; `v_r14:num`; `v_r15:num`; `v_rbp:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `br:x64_state` THEN BETA_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `final:x64_data` THEN
  SUBGOAL_THEN
    `(x64_regs final RDX = W64 0 /\ x64_regs final RAX = CHECKER_ACCEPT) <=>
     (~(x64_regs final RDX = W64 1) /\
      completed_pending phase_a installed pending_pred pending_run)`
    (fun h -> REWRITE_TAC[GSYM h]) THENL
   [MATCH_MP_TAC PENDING_REGISTER_ACCEPT THEN
    EXISTS_TAC `phase_b:word64->l_mem->(word64 list # l_mem) l_result` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC PENDING_EXACT_PROCESS_STATUS THEN
    EXISTS_TAC `phase_b:word64->l_mem->(word64 list # l_mem) l_result` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ASM_REWRITE_TAC[] THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_main_tail_theorems =
 [ "W64_ADD_W64", W64_ADD_W64;
   "X64_MAIN_TAIL_ADJUST_SP", X64_MAIN_TAIL_ADJUST_SP;
   "X64_MAIN_TAIL_ADD8", X64_MAIN_TAIL_ADD8;
   "X64_MAIN_TAIL_PUSH_SP", X64_MAIN_TAIL_PUSH_SP;
   "X64_WITHIN_ADD_RI", X64_WITHIN_ADD_RI;
   "X64_WITHIN_POP_R", X64_WITHIN_POP_R;
   "X64_WITHIN_JMP", X64_WITHIN_JMP;
   "X64_MAIN_TAIL_POP_STEP", X64_MAIN_TAIL_POP_STEP;
   "X64_MAIN_TAIL_BOUNDED_10", X64_MAIN_TAIL_BOUNDED_10;
   "X64_MAIN_TAIL_GUARD_BOUNDED_15", X64_MAIN_TAIL_GUARD_BOUNDED_15;
   "X64_MAIN_END_TO_END_TAIL_GUARD", X64_MAIN_END_TO_END_TAIL_GUARD;
   "X64_MAIN_END_TO_END_STATUS", X64_MAIN_END_TO_END_STATUS ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 main tail theorem: " ^ name);
      Printf.printf "[X64 MAIN TAIL VERIFIED] %s\n%!" name)
    x64_main_tail_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_main_tail";;
