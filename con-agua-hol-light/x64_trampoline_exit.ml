(* ========================================================================= *)
(* x64_trampoline_exit.ml: Faithful HOL Light port of `X64ReturnHoare.v` and *)
(* `AguaLTrampolineExit.v`:                                                  *)
(*   1. Real `RET` continuation Hoare contracts (`x64_return_triple`,        *)
(*      `X64_RETURN_WEAKEN`, `X64_RETURN_INSTRUCTION`, `X64_RETURN_BOUNDED`).*)
(*   2. System V callee-saved trampoline epilogue (`POP R15; POP RBX;        *)
(*      POP R12; POP R13; POP R14; POP RBP; RET`) restoring all 6 callee-    *)
(*      saved registers from the trampoline frame and returning via `RET`    *)
(*      to the return word at `[sp]` in exact 7 bounded x64 instructions     *)
(*      (`X64_TRAMPOLINE_FINISH_BOUNDED_7`), preserving `RAX`, `RDX`, `dmem`.*)
(*   3. Full `SUC (k + 22)`-step composition: `CALL` -> checker body (`k`)   *)
(*      -> 7-step trampoline `POP..RET` -> 10-step `main` continuation tail  *)
(*      -> 5-step `print_verdict` guard -> `PENDING_EXACT_PROCESS_STATUS`    *)
(*      plus `X64_EV_NONEMPTY` constructive non-vacuity (`X64_FULL_EV_EXISTS`). *)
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
open X64_main_tail;;

(* ------------------------------------------------------------------------- *)
(* Part 1: `X64ReturnHoare.v` — Real `RET` continuation contracts            *)
(* ------------------------------------------------------------------------- *)
let x64_return_triple = new_definition
 `x64_return_triple exe entry target P Q <=>
    !d K. P d /\ (!t. Q t ==> x64_ev exe K (MK_x64_state t target)) ==>
          x64_ev exe K (MK_x64_state d entry)`;;

let X64_RETURN_WEAKEN = prove
 (`!exe entry target P P' Q Q'.
     (!d. P' d ==> P d) /\ (!d. Q d ==> Q' d) /\
     x64_return_triple exe entry target P Q ==>
     x64_return_triple exe entry target P' Q'`,
  REWRITE_TAC[x64_return_triple] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `t:x64_data` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_RETURN_INSTRUCTION = prove
 (`!exe pc npc d target.
     x64_fetch exe pc = SOME (XRet, npc) /\
     x64_load 8 (x64_dmem d) (x64_regs d RSP) = SOME (U64 target) ==>
     x64_return_triple exe pc target
       (\t. t = d)
       (\t. t = x64_set_reg d RSP (w64_add (x64_regs d RSP) (W64 8)) /\
            x64_regs t RSP = w64_add (x64_regs d RSP) (W64 8) /\
            x64_regs t RAX = x64_regs d RAX /\
            x64_regs t RDX = x64_regs d RDX /\
            x64_dmem t = x64_dmem d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_return_triple] THEN BETA_TAC THEN
  X_GEN_TAC `t0:x64_data` THEN X_GEN_TAC `K:x64_state->bool` THEN
  DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT2 X64_EV_RULES) THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
    LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[x64_read_mem_all; W64_U64] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[x64_regs; x64_dmem; x64_set_reg; put_reg; distinctness "reg16"]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: `AguaLTrampolineExit.v` — 7-step System V callee-saved epilogue   *)
(* (`POP R15; POP RBX; POP R12; POP R13; POP R14; POP RBP; RET`)             *)
(* ------------------------------------------------------------------------- *)
let x64_trampoline_saves = new_definition
 `x64_trampoline_saves m sp_base orig target <=>
    x64_load 8 m (W64 sp_base)        = SOME (U64 (x64_regs orig R15)) /\
    x64_load 8 m (W64 (sp_base + 8))  = SOME (U64 (x64_regs orig RBX)) /\
    x64_load 8 m (W64 (sp_base + 16)) = SOME (U64 (x64_regs orig R12)) /\
    x64_load 8 m (W64 (sp_base + 24)) = SOME (U64 (x64_regs orig R13)) /\
    x64_load 8 m (W64 (sp_base + 32)) = SOME (U64 (x64_regs orig R14)) /\
    x64_load 8 m (W64 (sp_base + 40)) = SOME (U64 (x64_regs orig RBP)) /\
    x64_load 8 m (W64 (sp_base + 48)) = SOME (U64 target)`;;

let x64_trampoline_finish_code = new_definition
 `x64_trampoline_finish_code exe q0 q1 q2 q3 q4 q5 q6 q7 <=>
    x64_fetch exe q0 = SOME (XPop (XReg R15), q1) /\
    x64_fetch exe q1 = SOME (XPop (XReg RBX), q2) /\
    x64_fetch exe q2 = SOME (XPop (XReg R12), q3) /\
    x64_fetch exe q3 = SOME (XPop (XReg R13), q4) /\
    x64_fetch exe q4 = SOME (XPop (XReg R14), q5) /\
    x64_fetch exe q5 = SOME (XPop (XReg RBP), q6) /\
    x64_fetch exe q6 = SOME (XRet, q7)`;;

let x64_trampoline_returned = new_definition
 `x64_trampoline_returned sp_base orig src (d:x64_data) <=>
    x64_regs d RSP = W64 (sp_base + 56) /\
    x64_regs d R15 = x64_regs orig R15 /\
    x64_regs d RBX = x64_regs orig RBX /\
    x64_regs d R12 = x64_regs orig R12 /\
    x64_regs d R13 = x64_regs orig R13 /\
    x64_regs d R14 = x64_regs orig R14 /\
    x64_regs d RBP = x64_regs orig RBP /\
    x64_regs d RAX = x64_regs src RAX /\
    x64_regs d RDX = x64_regs src RDX /\
    x64_dmem d = x64_dmem src`;;

let X64_TRAMPOLINE_FINISH_BOUNDED_7 = prove
 (`!exe d orig sp_base target q0 q1 q2 q3 q4 q5 q6 q7.
     x64_trampoline_finish_code exe q0 q1 q2 q3 q4 q5 q6 q7 /\
     x64_regs d RSP = W64 sp_base /\
     x64_trampoline_saves (x64_dmem d) sp_base orig target ==>
     x64_within exe
       (\s. x64_pc s = target /\
            x64_trampoline_returned sp_base orig d (x64_machine s))
       7 (MK_x64_state d q0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_trampoline_finish_code; x64_trampoline_saves] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `7 = SUC (SUC (SUC (SUC (SUC (SUC (SUC 0))))))` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  (* Step 1: POP R15 at sp_base *)
  MATCH_MP_TAC X64_MAIN_TAIL_POP_STEP THEN
  MAP_EVERY EXISTS_TAC [`q1:word64`; `R15`; `sp_base:num`; `U64 (x64_regs orig R15)`] THEN
  ASM_REWRITE_TAC[] THEN
  (* Step 2: POP RBX at sp_base + 8 *)
  MATCH_MP_TAC X64_MAIN_TAIL_POP_STEP THEN
  MAP_EVERY EXISTS_TAC [`q2:word64`; `RBX`; `sp_base + 8`; `U64 (x64_regs orig RBX)`] THEN
  ASM_REWRITE_TAC[x64_regs; x64_dmem; x64_set_reg; put_reg; distinctness "reg16"] THEN
  (* Step 3: POP R12 at sp_base + 16 *)
  MATCH_MP_TAC X64_MAIN_TAIL_POP_STEP THEN
  MAP_EVERY EXISTS_TAC [`q3:word64`; `R12`; `sp_base + 16`; `U64 (x64_regs orig R12)`] THEN
  SUBGOAL_THEN `(sp_base + 8) + 8 = sp_base + 16` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN SUBGOAL_THEN `8 + 8 = 16` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; REFL_TAC]; ALL_TAC] THEN
  ASM_REWRITE_TAC[x64_regs; x64_dmem; x64_set_reg; put_reg; distinctness "reg16"] THEN
  (* Step 4: POP R13 at sp_base + 24 *)
  MATCH_MP_TAC X64_MAIN_TAIL_POP_STEP THEN
  MAP_EVERY EXISTS_TAC [`q4:word64`; `R13`; `sp_base + 24`; `U64 (x64_regs orig R13)`] THEN
  SUBGOAL_THEN `(sp_base + 16) + 8 = sp_base + 24` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN SUBGOAL_THEN `16 + 8 = 24` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; REFL_TAC]; ALL_TAC] THEN
  ASM_REWRITE_TAC[x64_regs; x64_dmem; x64_set_reg; put_reg; distinctness "reg16"] THEN
  (* Step 5: POP R14 at sp_base + 32 *)
  MATCH_MP_TAC X64_MAIN_TAIL_POP_STEP THEN
  MAP_EVERY EXISTS_TAC [`q5:word64`; `R14`; `sp_base + 32`; `U64 (x64_regs orig R14)`] THEN
  SUBGOAL_THEN `(sp_base + 24) + 8 = sp_base + 32` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN SUBGOAL_THEN `24 + 8 = 32` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; REFL_TAC]; ALL_TAC] THEN
  ASM_REWRITE_TAC[x64_regs; x64_dmem; x64_set_reg; put_reg; distinctness "reg16"] THEN
  (* Step 6: POP RBP at sp_base + 40 *)
  MATCH_MP_TAC X64_MAIN_TAIL_POP_STEP THEN
  MAP_EVERY EXISTS_TAC [`q6:word64`; `RBP`; `sp_base + 40`; `U64 (x64_regs orig RBP)`] THEN
  SUBGOAL_THEN `(sp_base + 32) + 8 = sp_base + 40` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN SUBGOAL_THEN `32 + 8 = 40` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; REFL_TAC]; ALL_TAC] THEN
  ASM_REWRITE_TAC[x64_regs; x64_dmem; x64_set_reg; put_reg; distinctness "reg16"] THEN
  (* Step 7: RET loading target from sp_base + 48, advancing RSP to sp_base + 56 *)
  MATCH_MP_TAC X64_WITHIN_RET THEN
  MAP_EVERY EXISTS_TAC [`q7:word64`; `U64 target`] THEN
  SUBGOAL_THEN `(sp_base + 40) + 8 = sp_base + 48` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN SUBGOAL_THEN `40 + 8 = 48` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; REFL_TAC]; ALL_TAC] THEN
  ASM_REWRITE_TAC[x64_regs; x64_dmem; x64_set_reg; put_reg; distinctness "reg16";
    X64_MAIN_TAIL_ADD8; W64_U64; x64_within] THEN
  BETA_TAC THEN
  SUBGOAL_THEN `(sp_base + 48) + 8 = sp_base + 56` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN SUBGOAL_THEN `48 + 8 = 56` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; REFL_TAC]; ALL_TAC] THEN
  REWRITE_TAC[x64_pc; x64_machine; x64_trampoline_returned; x64_regs; x64_dmem;
    x64_set_reg; put_reg; distinctness "reg16"; W64_U64]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: Status observation invariance under callee-saved restoration      *)
(* ------------------------------------------------------------------------- *)
let L_SOURCE_REPLY_CONG = prove
 (`!res d1 d2.
     x64_regs d2 RAX = x64_regs d1 RAX /\
     x64_regs d2 RDX = x64_regs d1 RDX /\
     l_source_reply res d1 ==>
     l_source_reply res d2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[l_source_reply] THEN ASM_REWRITE_TAC[]);;

let STATUS_PHASE_OBS_CONG = prove
 (`!tags phase_a phase_b failing_item d1 d2.
     x64_regs d2 RAX = x64_regs d1 RAX /\
     x64_regs d2 RDX = x64_regs d1 RDX /\
     status_phase_obs tags phase_a phase_b failing_item d1 ==>
     status_phase_obs tags phase_a phase_b failing_item d2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[status_phase_obs; l_source_reply] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: Full `SUC (k + 22)`-Step Bounded Composition:                     *)
(*   CALL checker -> checker body (k) -> 7-step trampoline POP..RET ->       *)
(*   10-step main tail -> 5-step print_verdict guard ->                      *)
(*   exact pending status + constructive non-vacuity (`X64_FULL_EV_EXISTS`)  *)
(* ------------------------------------------------------------------------- *)
let X64_TRAMPOLINE_FULL_STATUS_BOUNDED = prove
 (`!exe k d orig sp_base p_call p_ret p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
    q0 q1 q2 q3 q4 q5 q6 q7
    checker_lbl print_lbl p_pr1 p_pr2 p_pr3 p_pr4 p_pr5 accept_lbl old_call
    v_rbx v_r12 v_r13 v_r14 v_r15 v_rbp
    phase_a phase_b installed pending_pred pending_run failing_item.
     x64_fetch exe p_call = SOME (XCall checker_lbl, p_ret) /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME old_call /\
     x64_trampoline_finish_code exe q0 q1 q2 q3 q4 q5 q6 q7 /\
     x64_main_tail_code exe p_ret p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 print_lbl /\
     x64_print_guard_code exe (x64_labels exe print_lbl) p_pr1 p_pr2 p_pr3 p_pr4 p_pr5 accept_lbl /\
     pending_phase_a_classified phase_a installed pending_pred /\
     pending_phase_b_spec phase_b pending_pred pending_run /\
     x64_within exe
       (\s. x64_pc s = q0 /\
            x64_regs (x64_machine s) RSP = W64 sp_base /\
            x64_trampoline_saves (x64_dmem (x64_machine s)) sp_base orig p_ret /\
            x64_main_tail_saves (x64_dmem (x64_machine s)) (sp_base + 48)
              v_rbx v_r12 v_r13 v_r14 v_r15 v_rbp /\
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
            x64_regs (x64_machine s) RSP = W64 ((sp_base + 48) + 376))
       (SUC (k + 22)) (MK_x64_state d p_call)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `k + 22 = (k + 7) + 15` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN SUBGOAL_THEN `7 + 15 = 22` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; REFL_TAC]; ALL_TAC] THEN
  MATCH_MP_TAC X64_MAIN_END_TO_END_STATUS THEN
  MAP_EVERY EXISTS_TAC
    [`p_ret:word64`; `p1:word64`; `p2:word64`; `p3:word64`; `p4:word64`;
     `p5:word64`; `p6:word64`; `p7:word64`; `p8:word64`; `p9:word64`; `p10:word64`;
     `checker_lbl:num list`; `print_lbl:num list`;
     `p_pr1:word64`; `p_pr2:word64`; `p_pr3:word64`; `p_pr4:word64`; `old_call:num`;
     `v_rbx:num`; `v_r12:num`; `v_r13:num`; `v_r14:num`; `v_r15:num`; `v_rbp:num`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC X64_WITHIN_ADD THEN
  EXISTS_TAC
    `\s. x64_pc s = q0 /\
         x64_regs (x64_machine s) RSP = W64 sp_base /\
         x64_trampoline_saves (x64_dmem (x64_machine s)) sp_base orig p_ret /\
         x64_main_tail_saves (x64_dmem (x64_machine s)) (sp_base + 48)
           v_rbx v_r12 v_r13 v_r14 v_r15 v_rbp /\
         status_phase_obs pinned_reason_tags phase_a phase_b failing_item (x64_machine s)` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `st:x64_state` THEN BETA_TAC THEN
  MP_TAC (ISPEC `st:x64_state` (cases "x64_state")) THEN
  DISCH_THEN (X_CHOOSE_THEN `d_body:x64_data` (X_CHOOSE_THEN `pc_body:word64` SUBST1_TAC)) THEN
  REWRITE_TAC[x64_pc; x64_machine] THEN
  DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC X64_WITHIN_WEAKEN THEN
  EXISTS_TAC
    `\s. x64_pc s = p_ret /\
         x64_trampoline_returned sp_base orig d_body (x64_machine s)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_TRAMPOLINE_FINISH_BOUNDED_7 THEN
    MAP_EVERY EXISTS_TAC
      [`q1:word64`; `q2:word64`; `q3:word64`; `q4:word64`;
       `q5:word64`; `q6:word64`; `q7:word64`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `ret_s:x64_state` THEN BETA_TAC THEN
    REWRITE_TAC[x64_trampoline_returned] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(sp_base + 48) + 8 = sp_base + 56` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM ADD_ASSOC] THEN SUBGOAL_THEN `48 + 8 = 56` SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; REFL_TAC]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC STATUS_PHASE_OBS_CONG THEN
      EXISTS_TAC `d_body:x64_data` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

let X64_TRAMPOLINE_FULL_STATUS_NONEMPTY = prove
 (`!exe k d orig sp_base p_call p_ret p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
    q0 q1 q2 q3 q4 q5 q6 q7
    checker_lbl print_lbl p_pr1 p_pr2 p_pr3 p_pr4 p_pr5 accept_lbl old_call
    v_rbx v_r12 v_r13 v_r14 v_r15 v_rbp
    phase_a phase_b installed pending_pred pending_run failing_item.
     x64_fetch exe p_call = SOME (XCall checker_lbl, p_ret) /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME old_call /\
     x64_trampoline_finish_code exe q0 q1 q2 q3 q4 q5 q6 q7 /\
     x64_main_tail_code exe p_ret p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 print_lbl /\
     x64_print_guard_code exe (x64_labels exe print_lbl) p_pr1 p_pr2 p_pr3 p_pr4 p_pr5 accept_lbl /\
     pending_phase_a_classified phase_a installed pending_pred /\
     pending_phase_b_spec phase_b pending_pred pending_run /\
     x64_within exe
       (\s. x64_pc s = q0 /\
            x64_regs (x64_machine s) RSP = W64 sp_base /\
            x64_trampoline_saves (x64_dmem (x64_machine s)) sp_base orig p_ret /\
            x64_main_tail_saves (x64_dmem (x64_machine s)) (sp_base + 48)
              v_rbx v_r12 v_r13 v_r14 v_r15 v_rbp /\
            status_phase_obs pinned_reason_tags phase_a phase_b failing_item (x64_machine s))
       k (MK_x64_state (x64_call_state d p_ret) (x64_labels exe checker_lbl)) ==>
     ?s final.
       status_phase_obs pinned_reason_tags phase_a phase_b failing_item final /\
       exact_process_status phase_a failing_item
         (completed_pending phase_a installed pending_pred pending_run) final /\
       (x64_pc s = x64_labels exe accept_lbl <=>
        ~(x64_regs final RDX = W64 1) /\
        completed_pending phase_a installed pending_pred pending_run) /\
       (~(x64_pc s = x64_labels exe accept_lbl) ==> x64_pc s = p_pr5) /\
       x64_regs (x64_machine s) RSP = W64 ((sp_base + 48) + 376)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL
    [`exe:x64_exec`; `k:num`; `d:x64_data`; `orig:x64_data`; `sp_base:num`;
     `p_call:word64`; `p_ret:word64`; `p1:word64`; `p2:word64`; `p3:word64`;
     `p4:word64`; `p5:word64`; `p6:word64`; `p7:word64`; `p8:word64`; `p9:word64`; `p10:word64`;
     `q0:word64`; `q1:word64`; `q2:word64`; `q3:word64`; `q4:word64`; `q5:word64`; `q6:word64`; `q7:word64`;
     `checker_lbl:num list`; `print_lbl:num list`;
     `p_pr1:word64`; `p_pr2:word64`; `p_pr3:word64`; `p_pr4:word64`; `p_pr5:word64`;
     `accept_lbl:num list`; `old_call:num`;
     `v_rbx:num`; `v_r12:num`; `v_r13:num`; `v_r14:num`; `v_r15:num`; `v_rbp:num`;
     `phase_a:(word64 list # l_mem) l_result`;
     `phase_b:word64->l_mem->(word64 list # l_mem) l_result`;
     `installed:l_mem->bool`; `pending_pred:l_mem->word64->bool`;
     `pending_run:l_mem->word64->l_mem->bool`; `failing_item:word64->bool`]
    X64_TRAMPOLINE_FULL_STATUS_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN (MP_TAC o MATCH_MP X64_WITHIN_IMP_EV) THEN
  DISCH_THEN (MP_TAC o MATCH_MP X64_EV_NONEMPTY) THEN
  BETA_TAC THEN DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_trampoline_exit_theorems =
 [ "X64_RETURN_WEAKEN", X64_RETURN_WEAKEN;
   "X64_RETURN_INSTRUCTION", X64_RETURN_INSTRUCTION;
   "X64_TRAMPOLINE_FINISH_BOUNDED_7", X64_TRAMPOLINE_FINISH_BOUNDED_7;
   "L_SOURCE_REPLY_CONG", L_SOURCE_REPLY_CONG;
   "STATUS_PHASE_OBS_CONG", STATUS_PHASE_OBS_CONG;
   "X64_TRAMPOLINE_FULL_STATUS_BOUNDED", X64_TRAMPOLINE_FULL_STATUS_BOUNDED;
   "X64_TRAMPOLINE_FULL_STATUS_NONEMPTY", X64_TRAMPOLINE_FULL_STATUS_NONEMPTY ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 trampoline exit theorem: " ^ name);
      Printf.printf "[X64 TRAMPOLINE EXIT VERIFIED] %s\n%!" name)
    x64_trampoline_exit_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_trampoline_exit";;
