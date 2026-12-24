(* ========================================================================= *)
(* x64_execution_bound.ml: Faithful HOL Light port of `X64ExecutionBound.v`  *)
(* proving finite step bounds, bounded-step reachability (`x64_within`),     *)
(* soundness into `x64_ev`, constructive non-vacuity (`X64_EV_NONEMPTY` —    *)
(* every `x64_ev` trace actually reaches a concrete state satisfying `Q`!),  *)
(* and exact concrete step bounds (3 instructions for guard fall-through,    *)
(* 6 instructions for small-region decline) on the pinned `checker.s`        *)
(* `ca_start_block` + `ca_decline_block`.                                    *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats.                                                      *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open X64_elf_call;;
open Agua_driver_guard;;

(* ------------------------------------------------------------------------- *)
(* Step-bounded reachability (`X64ExecutionBound.Within`)                    *)
(* ------------------------------------------------------------------------- *)
let x64_within = new_recursive_definition num_RECURSION
 `(!exe Q s. x64_within exe Q 0 s <=> Q s) /\
  (!exe Q n s. x64_within exe Q (SUC n) s <=> Q s \/ x64_step_all exe (x64_within exe Q n) s)`;;

let X64_WITHIN_NEXT = prove
 (`!n exe Q s. x64_within exe Q n s ==> x64_within exe Q (SUC n) s`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[x64_within] THENL
   [DISCH_TAC THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
     [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN
      MP_TAC (SPECL [`exe:x64_exec`; `x64_within exe Q n`; `x64_within exe Q (SUC n)`]
        X64_STEP_ALL_MONO) THEN
      ANTS_TAC THENL
       [GEN_TAC THEN MATCH_ACCEPT_TAC (ASSUME `!exe Q s. x64_within exe Q n s ==> x64_within exe Q (SUC n) s`);
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]]);;

let X64_WITHIN_MONO = prove
 (`!exe Q n m s. n <= m /\ x64_within exe Q n s ==> x64_within exe Q m s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_THEN `d:num` SUBST1_TAC) MP_TAC) THEN
  SPEC_TAC (`d:num`, `d:num`) THEN INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
  DISCH_TAC THEN MATCH_MP_TAC X64_WITHIN_NEXT THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_WITHIN_IMP_EV = prove
 (`!n exe Q s. x64_within exe Q n s ==> x64_ev exe Q s`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[x64_within] THENL
   [MATCH_ACCEPT_TAC (CONJUNCT1 X64_EV_RULES);
    DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
     [MATCH_MP_TAC (CONJUNCT1 X64_EV_RULES) THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC (CONJUNCT2 X64_EV_RULES) THEN
      MP_TAC (SPECL [`exe:x64_exec`; `x64_within exe Q n`; `x64_ev exe Q`]
        X64_STEP_ALL_MONO) THEN
      ANTS_TAC THENL
       [GEN_TAC THEN MATCH_ACCEPT_TAC (ASSUME `!exe Q s. x64_within exe Q n s ==> x64_ev exe Q s`);
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* Constructive non-vacuity (`X64ExecutionBound.terminates_nonempty`):       *)
(* every predicate-transformer step preserves satisfiability, so `x64_ev`    *)
(* NEVER succeeds vacuously when `Q` is unsatisfiable.                       *)
(* ------------------------------------------------------------------------- *)
let X64_READ_MEM_NONEMPTY = prove
 (`!n d a k. x64_read_mem_all n d a k ==> ?v d'. k v d'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_read_mem_all] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `v:num` SUBST1_TAC)
    (ISPEC `x64_load n (x64_dmem d) a` X64_OPTION_CASES) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `W64 v` THEN EXISTS_TAC `d:x64_data` THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_WRITE_MEM_NONEMPTY = prove
 (`!n d a v k. x64_write_mem_all n d a v k ==> ?d'. k d'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_write_mem_all] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `old:num` SUBST1_TAC)
    (ISPEC `x64_load n (x64_dmem d) a` X64_OPTION_CASES) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `x64_set_mem d (x64_store n (x64_dmem d) a (U64 v))` THEN
  FIRST_ASSUM ACCEPT_TAC);;

let X64_READ_RM_NONEMPTY = prove
 (`!rm n d k. x64_read_rm_all n d rm k ==> ?v d'. k v d'`,
  MATCH_MP_TAC x64_rm_INDUCT THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_read_rm_all] THENL
   [DISCH_TAC THEN
    EXISTS_TAC `W64 (U64 (x64_regs d a) MOD bytes_modulus n)` THEN
    EXISTS_TAC `d:x64_data` THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_ACCEPT_TAC X64_READ_MEM_NONEMPTY]);;

let X64_READ_OP_NONEMPTY = prove
 (`!op d k. x64_read_op_all d op k ==> ?v d'. k v d'`,
  MATCH_MP_TAC x64_opnd_INDUCT THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_read_op_all] THENL
   [MATCH_ACCEPT_TAC X64_READ_RM_NONEMPTY;
    DISCH_TAC THEN EXISTS_TAC `a:word64` THEN EXISTS_TAC `d:x64_data` THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let X64_WRITE_RM_NONEMPTY = prove
 (`!rm n d v k. x64_write_rm_all n d rm v k ==> ?d'. k d'`,
  MATCH_MP_TAC x64_rm_INDUCT THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_write_rm_all] THENL
   [DISCH_TAC THEN
    EXISTS_TAC `x64_set_reg d a (W64 (U64 v MOD bytes_modulus n))` THEN
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_ACCEPT_TAC X64_WRITE_MEM_NONEMPTY]);;

let X64_STEP_ALL_NONEMPTY = prove
 (`!exe P s. x64_step_all exe P s ==> ?t. P t`,
  let prep =
    REWRITE_TAC[x64_interp_all; x64_undef_product_all; LET_DEF; LET_END_DEF] THEN
    BETA_TAC in
  let step_rm =
    DISCH_THEN (MP_TAC o MATCH_MP X64_READ_RM_NONEMPTY) THEN
    DISCH_THEN (CHOOSE_THEN (CHOOSE_THEN MP_TAC)) THEN BETA_TAC in
  let step_op =
    DISCH_THEN (MP_TAC o MATCH_MP X64_READ_OP_NONEMPTY) THEN
    DISCH_THEN (CHOOSE_THEN (CHOOSE_THEN MP_TAC)) THEN BETA_TAC in
  let step_mem =
    DISCH_THEN (MP_TAC o MATCH_MP X64_READ_MEM_NONEMPTY) THEN
    DISCH_THEN (CHOOSE_THEN (CHOOSE_THEN MP_TAC)) THEN BETA_TAC in
  let fin_wrm =
    DISCH_THEN (MP_TAC o MATCH_MP X64_WRITE_RM_NONEMPTY) THEN BETA_TAC THEN
    DISCH_THEN (CHOOSE_THEN ACCEPT_TAC) in
  let fin_wmem =
    DISCH_THEN (MP_TAC o MATCH_MP X64_WRITE_MEM_NONEMPTY) THEN BETA_TAC THEN
    DISCH_THEN (CHOOSE_THEN ACCEPT_TAC) in
  let fin_let = REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (SPECL [`exe:x64_exec`; `P:x64_state->bool`; `\t:x64_state. ?u:x64_state. P u`]
    X64_STEP_ALL_MONO) THEN
  ANTS_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN DISCH_TAC THEN EXISTS_TAC `s':x64_state` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN (fun hm -> MP_TAC (MATCH_MP hm (ASSUME `x64_step_all exe P s`))) THEN
  REWRITE_TAC[x64_step_all] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `p:x64_instr#word64` SUBST1_TAC)
    (ISPEC `x64_fetch exe (x64_pc s)` X64_OPTION_CASES) THEN
  REWRITE_TAC[] THEN
  SPEC_TAC (`p:x64_instr#word64`, `p:x64_instr#word64`) THEN
  MATCH_MP_TAC pair_INDUCT THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC x64_instr_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [(* XMov64 *)  prep THEN step_op THEN fin_wrm;
    (* XMov32 *)  prep THEN step_rm THEN fin_wrm;
    (* XMovZX8 *) prep THEN step_mem THEN DISCH_THEN ACCEPT_TAC;
    (* XMov8 *)   prep THEN step_rm THEN fin_wmem;
    (* XLea *)    prep THEN DISCH_THEN ACCEPT_TAC;
    (* XBin *)
    prep THEN SPEC_TAC (`a0:x64_bin`, `op:x64_bin`) THEN MATCH_MP_TAC x64_bin_INDUCT THEN
    REPEAT CONJ_TAC THEN REWRITE_TAC[] THENL
     [step_op THEN step_rm THEN fin_let THEN fin_wrm;
      step_op THEN step_rm THEN fin_let THEN fin_wrm;
      step_rm THEN step_op THEN fin_let THEN DISCH_THEN (MP_TAC o SPEC `F`) THEN fin_wrm;
      step_rm THEN step_op THEN fin_let THEN DISCH_THEN (MP_TAC o SPEC `F`) THEN fin_wrm;
      step_rm THEN step_op THEN fin_let THEN DISCH_THEN (MP_TAC o SPEC `F`) THEN fin_wrm];
    (* XCmp *)    prep THEN step_rm THEN step_op THEN DISCH_THEN ACCEPT_TAC;
    (* XIMul *)   prep THEN step_rm THEN step_op THEN fin_let THEN
                  DISCH_THEN (MP_TAC o SPECL [`F`; `F`; `F`; `F`]) THEN DISCH_THEN ACCEPT_TAC;
    (* XMul *)    prep THEN step_rm THEN fin_let THEN
                  DISCH_THEN (MP_TAC o SPECL [`F`; `F`; `F`; `F`]) THEN DISCH_THEN ACCEPT_TAC;
    (* XShift *)  prep THEN step_rm THEN fin_let THEN
                  COND_CASES_TAC THENL
                   [fin_wrm;
                    fin_let THEN DISCH_THEN (MP_TAC o SPECL [`F`; `F`; `F`]) THEN fin_wrm];
    (* XCmov *)   prep THEN step_rm THEN DISCH_THEN ACCEPT_TAC;
    (* XPush *)   prep THEN step_op THEN fin_let THEN fin_wmem;
    (* XPop *)    prep THEN step_mem THEN fin_wrm;
    (* XJump *)   prep THEN DISCH_THEN ACCEPT_TAC;
    (* XJumpIf *) prep THEN COND_CASES_TAC THEN DISCH_THEN ACCEPT_TAC;
    (* XCall *)   prep THEN fin_wmem;
    (* XRet *)    prep THEN step_mem THEN DISCH_THEN ACCEPT_TAC]);;

let X64_EV_NONEMPTY = prove
 (`!exe Q s. x64_ev exe Q s ==> ?t. Q t`,
  REPEAT GEN_TAC THEN
  MP_TAC (SPECL [`exe:x64_exec`; `Q:x64_state->bool`; `\s:x64_state. ?t:x64_state. Q t`]
    X64_EV_INDUCT) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `t:x64_state` THEN FIRST_ASSUM ACCEPT_TAC;
      GEN_TAC THEN DISCH_THEN (MP_TAC o MATCH_MP X64_STEP_ALL_NONEMPTY) THEN
      BETA_TAC THEN DISCH_THEN (CHOOSE_THEN ACCEPT_TAC)];
    DISCH_THEN MATCH_ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Exact single-step bounded rules + concrete 3-step / 6-step bounds on the  *)
(* pinned `checker.s` `ca_start_block` + `ca_decline_block`                  *)
(* ------------------------------------------------------------------------- *)
let X64_WITHIN_MOV_RI = prove
 (`!exe Q n d pc npc r imm.
     x64_fetch exe pc = SOME (XMov64 (XReg r) (XImm imm), npc) /\
     x64_within exe Q n (MK_x64_state (x64_set_reg d r imm) npc) ==>
     x64_within exe Q (SUC n) (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_within] THEN DISJ2_TAC THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
                  x64_read_op_all; X64_WRITE_REG64]);;

let X64_WITHIN_CMP_RR = prove
 (`!exe Q n d pc npc r1 r2.
     x64_fetch exe pc = SOME (XCmp (XReg r1) (XRM (XReg r2)), npc) /\
     x64_within exe Q n (MK_x64_state
       (x64_set_flags d (x64_sub_flags (x64_regs d r1) (x64_regs d r2)
          (w64_sub (x64_regs d r1) (x64_regs d r2)))) npc) ==>
     x64_within exe Q (SUC n) (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_within] THEN DISJ2_TAC THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
                  x64_read_op_all; X64_READ_REG64]);;

let X64_WITHIN_BRANCH = prove
 (`!exe Q n d pc npc cc tgt.
     x64_fetch exe pc = SOME (XJumpIf cc tgt, npc) /\
     x64_within exe Q n (MK_x64_state d (if x64_test_cond cc (x64_stat d) then x64_labels exe tgt else npc)) ==>
     x64_within exe Q (SUC n) (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_within] THEN DISJ2_TAC THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all] THEN
  COND_CASES_TAC THEN
  POP_ASSUM (fun hc -> FIRST_X_ASSUM (ACCEPT_TAC o REWRITE_RULE[hc])));;

let X64_WITHIN_RET = prove
 (`!exe Q n d pc npc ra.
     x64_fetch exe pc = SOME (XRet, npc) /\
     x64_load 8 (x64_dmem d) (x64_regs d RSP) = SOME ra /\
     x64_within exe Q n (MK_x64_state (x64_set_reg d RSP (w64_add (x64_regs d RSP) (W64 8))) (W64 ra)) ==>
     x64_within exe Q (SUC n) (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_within] THEN DISJ2_TAC THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
                  LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[x64_read_mem_all]);;

let X64_DRIVER_FALLTHROUGH_BOUNDED_3 = prove
 (`!prog addrOf exe k base size ip pp sp input pins target d.
     x64_host prog addrOf exe /\
     x64_segment prog k ca_start_block /\
     abi_call base size ip pp sp input pins target d /\
     CA_DRIVER_NEED <= size ==>
     x64_within exe
       (\s. x64_pc s = addrOf (SUC (SUC (SUC (SUC k)))) /\
            x64_machine s = driver_guard_state (W64 CA_DRIVER_NEED) d /\
            abi_call base size ip pp sp input pins target (x64_machine s))
       3 (MK_x64_state d (x64_labels exe LBL_CA_START))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ca_start_block] THEN STRIP_TAC THEN
  SUBGOAL_THEN `x64_labels exe LBL_CA_START = addrOf (SUC k)` SUBST1_TAC THENL
   [MATCH_MP_TAC X64_SEG_LABEL THEN
    MAP_EVERY EXISTS_TAC
      [`prog:x64_dir list`;
       `[XDirInstr (XMov64 (XReg RAX) (XImm (W64 CA_DRIVER_NEED)));
         XDirInstr (XCmp (XReg R9) (XRM (XReg RAX)));
         XDirInstr (XJumpIf CB LBL_CA_DRV_DECLINE)]`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment prog (SUC k)
    [XDirInstr (XMov64 (XReg RAX) (XImm (W64 CA_DRIVER_NEED)));
     XDirInstr (XCmp (XReg R9) (XRM (XReg RAX)));
     XDirInstr (XJumpIf CB LBL_CA_DRV_DECLINE)]` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_TAIL THEN EXISTS_TAC `XDirLabel LBL_CA_START` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment prog (SUC (SUC k))
    [XDirInstr (XCmp (XReg R9) (XRM (XReg RAX)));
     XDirInstr (XJumpIf CB LBL_CA_DRV_DECLINE)]` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_TAIL THEN
    EXISTS_TAC `XDirInstr (XMov64 (XReg RAX) (XImm (W64 CA_DRIVER_NEED)))` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment prog (SUC (SUC (SUC k)))
    [XDirInstr (XJumpIf CB LBL_CA_DRV_DECLINE)]` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_TAIL THEN
    EXISTS_TAC `XDirInstr (XCmp (XReg R9) (XRM (XReg RAX)))` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `3 = SUC (SUC (SUC 0))` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC X64_WITHIN_MOV_RI THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC k)):word64`; `RAX`; `W64 CA_DRIVER_NEED`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`;
      `[XDirInstr (XCmp (XReg R9) (XRM (XReg RAX))); XDirInstr (XJumpIf CB LBL_CA_DRV_DECLINE)]`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC X64_WITHIN_CMP_RR THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC (SUC k))):word64`; `R9`; `RAX`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[XDirInstr (XJumpIf CB LBL_CA_DRV_DECLINE)]`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC X64_WITHIN_BRANCH THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC (SUC (SUC k)))):word64`; `CB`; `LBL_CA_DRV_DECLINE`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[]:x64_dir list`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
    `x64_set_flags (x64_set_reg d RAX (W64 CA_DRIVER_NEED))
       (x64_sub_flags (x64_regs (x64_set_reg d RAX (W64 CA_DRIVER_NEED)) R9)
                      (x64_regs (x64_set_reg d RAX (W64 CA_DRIVER_NEED)) RAX)
                      (w64_sub (x64_regs (x64_set_reg d RAX (W64 CA_DRIVER_NEED)) R9)
                               (x64_regs (x64_set_reg d RAX (W64 CA_DRIVER_NEED)) RAX))) =
     driver_guard_state (W64 CA_DRIVER_NEED) d` SUBST1_TAC THENL
   [REWRITE_TAC[driver_guard_state; x64_regs; x64_set_reg; put_reg; distinctness "reg16"]; ALL_TAC] THEN
  SUBGOAL_THEN `~(x64_test_cond CB (x64_stat (driver_guard_state (W64 CA_DRIVER_NEED) d)))`
    (fun h -> REWRITE_TAC[h]) THENL
   [MP_TAC (ASSUME `abi_call base size ip pp sp input pins target d`) THEN
    REWRITE_TAC[abi_call] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[driver_guard_state; x64_test_cond; x64_stat; x64_set_flags;
                    x64_sub_flags; x64_flags_from_result; fl_cf; W64_SUB_BORROW_IFF;
                    U64_CA_DRIVER_NEED; U64_W64; NOT_LT] THEN
    SUBGOAL_THEN `size MOD WORD64_MOD = size` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `base + size` THEN
      ASM_REWRITE_TAC[LE_ADDR];
      FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[x64_within; x64_pc; x64_machine] THEN
    MATCH_MP_TAC DRIVER_GUARD_CALL THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_DRIVER_DECLINE_BOUNDED_6 = prove
 (`!prog addrOf exe k j base size ip pp sp input pins target d.
     x64_host prog addrOf exe /\
     x64_segment prog k ca_start_block /\
     x64_segment prog j ca_decline_block /\
     abi_call base size ip pp sp input pins target d /\
     size < CA_DRIVER_NEED ==>
     x64_within exe
       (\s. abi_returned_at sp d target (W64 0) (W64 1) s /\
            checker_exit_code (x64_machine s) = 3)
       6 (MK_x64_state d (x64_labels exe LBL_CA_START))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ca_start_block; ca_decline_block] THEN STRIP_TAC THEN
  SUBGOAL_THEN `x64_labels exe LBL_CA_START = addrOf (SUC k)` SUBST1_TAC THENL
   [MATCH_MP_TAC X64_SEG_LABEL THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`;
      `[XDirInstr (XMov64 (XReg RAX) (XImm (W64 CA_DRIVER_NEED)));
        XDirInstr (XCmp (XReg R9) (XRM (XReg RAX)));
        XDirInstr (XJumpIf CB LBL_CA_DRV_DECLINE)]`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_labels exe LBL_CA_DRV_DECLINE = addrOf (SUC j)` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_LABEL THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`;
      `[XDirInstr (XMov64 (XReg RAX) (XImm (W64 0)));
        XDirInstr (XMov64 (XReg RDX) (XImm (W64 1)));
        XDirInstr XRet]`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment prog (SUC k)
    [XDirInstr (XMov64 (XReg RAX) (XImm (W64 CA_DRIVER_NEED)));
     XDirInstr (XCmp (XReg R9) (XRM (XReg RAX)));
     XDirInstr (XJumpIf CB LBL_CA_DRV_DECLINE)]` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_TAIL THEN EXISTS_TAC `XDirLabel LBL_CA_START` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment prog (SUC (SUC k))
    [XDirInstr (XCmp (XReg R9) (XRM (XReg RAX)));
     XDirInstr (XJumpIf CB LBL_CA_DRV_DECLINE)]` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_TAIL THEN
    EXISTS_TAC `XDirInstr (XMov64 (XReg RAX) (XImm (W64 CA_DRIVER_NEED)))` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment prog (SUC (SUC (SUC k)))
    [XDirInstr (XJumpIf CB LBL_CA_DRV_DECLINE)]` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_TAIL THEN
    EXISTS_TAC `XDirInstr (XCmp (XReg R9) (XRM (XReg RAX)))` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment prog (SUC j)
    [XDirInstr (XMov64 (XReg RAX) (XImm (W64 0)));
     XDirInstr (XMov64 (XReg RDX) (XImm (W64 1)));
     XDirInstr XRet]` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_TAIL THEN EXISTS_TAC `XDirLabel LBL_CA_DRV_DECLINE` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment prog (SUC (SUC j))
    [XDirInstr (XMov64 (XReg RDX) (XImm (W64 1))); XDirInstr XRet]` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_TAIL THEN
    EXISTS_TAC `XDirInstr (XMov64 (XReg RAX) (XImm (W64 0)))` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment prog (SUC (SUC (SUC j))) [XDirInstr XRet]` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_TAIL THEN
    EXISTS_TAC `XDirInstr (XMov64 (XReg RDX) (XImm (W64 1)))` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `6 = SUC (SUC (SUC (SUC (SUC (SUC 0)))))` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC X64_WITHIN_MOV_RI THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC k)):word64`; `RAX`; `W64 CA_DRIVER_NEED`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`;
      `[XDirInstr (XCmp (XReg R9) (XRM (XReg RAX))); XDirInstr (XJumpIf CB LBL_CA_DRV_DECLINE)]`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC X64_WITHIN_CMP_RR THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC (SUC k))):word64`; `R9`; `RAX`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[XDirInstr (XJumpIf CB LBL_CA_DRV_DECLINE)]`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC X64_WITHIN_BRANCH THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC (SUC (SUC k)))):word64`; `CB`; `LBL_CA_DRV_DECLINE`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[]:x64_dir list`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
    `x64_set_flags (x64_set_reg d RAX (W64 CA_DRIVER_NEED))
       (x64_sub_flags (x64_regs (x64_set_reg d RAX (W64 CA_DRIVER_NEED)) R9)
                      (x64_regs (x64_set_reg d RAX (W64 CA_DRIVER_NEED)) RAX)
                      (w64_sub (x64_regs (x64_set_reg d RAX (W64 CA_DRIVER_NEED)) R9)
                               (x64_regs (x64_set_reg d RAX (W64 CA_DRIVER_NEED)) RAX))) =
     driver_guard_state (W64 CA_DRIVER_NEED) d` SUBST1_TAC THENL
   [REWRITE_TAC[driver_guard_state; x64_regs; x64_set_reg; put_reg; distinctness "reg16"]; ALL_TAC] THEN
  MP_TAC (ASSUME `abi_call base size ip pp sp input pins target d`) THEN
  REWRITE_TAC[abi_call] THEN STRIP_TAC THEN
  SUBGOAL_THEN `x64_test_cond CB (x64_stat (driver_guard_state (W64 CA_DRIVER_NEED) d))`
    (fun h -> ASM_REWRITE_TAC[h]) THENL
   [ASM_REWRITE_TAC[driver_guard_state; x64_test_cond; x64_stat; x64_set_flags;
                    x64_sub_flags; x64_flags_from_result; fl_cf; W64_SUB_BORROW_IFF;
                    U64_CA_DRIVER_NEED; U64_W64] THEN
    SUBGOAL_THEN `size MOD WORD64_MOD = size` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `base + size` THEN
      ASM_REWRITE_TAC[LE_ADDR];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_WITHIN_MOV_RI THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC j)):word64`; `RAX`; `W64 0`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`;
      `[XDirInstr (XMov64 (XReg RDX) (XImm (W64 1))); XDirInstr XRet]`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC X64_WITHIN_MOV_RI THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC (SUC j))):word64`; `RDX`; `W64 1`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[XDirInstr XRet]`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC X64_WITHIN_RET THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC (SUC (SUC j)))):word64`; `U64 target`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[]:x64_dir list`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[driver_guard_state; x64_dmem; x64_regs; x64_set_reg;
                    x64_set_flags; put_reg; distinctness "reg16"];
    REWRITE_TAC[x64_within; abi_returned_at; x64_pc; x64_machine; W64_U64] THEN
    CONJ_TAC THENL
     [MP_TAC (SPECL [`sp:num`; `d:x64_data`; `W64 CA_DRIVER_NEED`] DRIVER_DECLINED_RETURN) THEN
      ASM_REWRITE_TAC[driver_declined; driver_guard_state; x64_regs; x64_set_reg;
                      x64_set_flags; put_reg; distinctness "reg16"];
      MATCH_MP_TAC EXIT_RESOURCE THEN
      REWRITE_TAC[x64_regs; x64_set_reg; put_reg; distinctness "reg16"]]]);;

let X64_DRIVER_DISPATCH_BOUNDED_6 = prove
 (`!prog addrOf exe k j base size ip pp sp input pins target d.
     x64_host prog addrOf exe /\
     x64_segment prog k ca_start_block /\
     x64_segment prog j ca_decline_block /\
     abi_call base size ip pp sp input pins target d ==>
     (size < CA_DRIVER_NEED /\
      x64_within exe
        (\s. abi_returned_at sp d target (W64 0) (W64 1) s /\
             checker_exit_code (x64_machine s) = 3)
        6 (MK_x64_state d (x64_labels exe LBL_CA_START))) \/
     (CA_DRIVER_NEED <= size /\
      x64_within exe
        (\s. x64_pc s = addrOf (SUC (SUC (SUC (SUC k)))) /\
             x64_machine s = driver_guard_state (W64 CA_DRIVER_NEED) d /\
             abi_call base size ip pp sp input pins target (x64_machine s))
        6 (MK_x64_state d (x64_labels exe LBL_CA_START)))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `size < CA_DRIVER_NEED` THENL
   [DISJ1_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC X64_DRIVER_DECLINE_BOUNDED_6 THEN
      MAP_EVERY EXISTS_TAC
        [`prog:x64_dir list`; `addrOf:num->word64`; `k:num`; `j:num`; `base:num`; `size:num`;
         `ip:num`; `pp:num`; `input:byte8 list`; `pins:byte8 list`] THEN
      ASM_REWRITE_TAC[]];
    DISJ2_TAC THEN
    SUBGOAL_THEN `CA_DRIVER_NEED <= size` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM NOT_LT]; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC X64_WITHIN_MONO THEN EXISTS_TAC `3` THEN
      CONJ_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV;
        MATCH_MP_TAC X64_DRIVER_FALLTHROUGH_BOUNDED_3 THEN
        MAP_EVERY EXISTS_TAC [`prog:x64_dir list`] THEN
        ASM_REWRITE_TAC[]]]]);;

let x64_execution_bound_theorems = [
  "X64_WITHIN_NEXT", X64_WITHIN_NEXT;
  "X64_WITHIN_MONO", X64_WITHIN_MONO;
  "X64_WITHIN_IMP_EV", X64_WITHIN_IMP_EV;
  "X64_STEP_ALL_NONEMPTY", X64_STEP_ALL_NONEMPTY;
  "X64_EV_NONEMPTY", X64_EV_NONEMPTY;
  "X64_WITHIN_MOV_RI", X64_WITHIN_MOV_RI;
  "X64_WITHIN_CMP_RR", X64_WITHIN_CMP_RR;
  "X64_WITHIN_BRANCH", X64_WITHIN_BRANCH;
  "X64_WITHIN_RET", X64_WITHIN_RET;
  "X64_DRIVER_FALLTHROUGH_BOUNDED_3", X64_DRIVER_FALLTHROUGH_BOUNDED_3;
  "X64_DRIVER_DECLINE_BOUNDED_6", X64_DRIVER_DECLINE_BOUNDED_6;
  "X64_DRIVER_DISPATCH_BOUNDED_6", X64_DRIVER_DISPATCH_BOUNDED_6;
];;

let () =
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Nonclosed ConAgua x64 execution bound theorem: " ^ name);
    Printf.printf "[X64 EXECUTION BOUND VERIFIED] %s\n%!" name
  ) x64_execution_bound_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_execution_bound";;
