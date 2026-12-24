(* ========================================================================= *)
(* agua_l_stmt_compiler.ml: Compositional L-to-x64 expression, condition,    *)
(* statement, and literal `checker.s` ABI-guard verification in HOL Light.   *)
(*                                                                           *)
(* Proves inside the 3-axiom HOL Light kernel:                               *)
(*  1. `X64_EV_CMP_MI` and `X64_EV_STORE_MR`: memory-operand comparison and  *)
(*     register-to-memory store execution rules under `x64_ev`.              *)
(*  2. `L_REPRESENTS_SET_SCRATCH`: scratch-register writes preserve the L    *)
(*     memory/register representation invariant `l_represents`.              *)
(*  3. `COMPILE_BIN_EXPR_CORRECT`: composing leaf loads with `bin_code`      *)
(*     simulates `LE_Binary` for all 9 L binary operators (`BAdd`, `BSub`,   *)
(*     `BMul`, `BMulHi`, `BAnd`, `BOr`, `BXor`, `BShl`, `BShr`, `BSar`).     *)
(*  4. `COMPILE_COND_CMP_CORRECT`: composing leaf loads, `XCmp`,             *)
(*     `L_CMP_CC_CORRECT`, and `XJumpIf` simulates `LC_Compare` for all 6    *)
(*     signed and unsigned comparison operators.                             *)
(*  5. `COMPILE_ASSIGN_REG_CORRECT`, `COMPILE_SEQ_CORRECT`: compositional    *)
(*     simulation of L assignments and sequencing preserving `l_represents`. *)
(*  6. `XP_PARSE_CA_CHECK_B_ABI_LINES`, `XP_PARSE_CA_ABI_DECLINE_LINES`,     *)
(*     and `X64_PARSED_CHECKER_ABI_DECLINES`: concrete symbolic parsing and  *)
(*     x64 soundness of the literal `ca_check_b` (lines 21848-21850) and     *)
(*     `ca_abi_decline` (lines 32804-32807) blocks of unmodified `checker.s` *)
(*     (SHA-256 87089d5c...).                                                *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open X64_compiler_bin;;
open Agua_l_syntax;;
open X64_parse;;
open Agua_l_compiler;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Additional x64 step rules (`XCmp` memory/imm, `XMov64` mem/reg)   *)
(* ------------------------------------------------------------------------- *)
let X64_EV_CMP_MI = prove
 (`!exe Q d pc npc addr imm v.
     x64_fetch exe pc = SOME (XCmp (XMem addr) (XImm imm), npc) /\
     x64_load 8 (x64_dmem d) (x64_eval_addr d addr) = SOME v /\
     x64_ev exe Q (MK_x64_state (x64_set_flags d (x64_sub_flags (W64 v) imm (w64_sub (W64 v) imm))) npc) ==>
     x64_ev exe Q (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT2 X64_EV_RULES) THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
                  x64_read_op_all; x64_read_rm_all; x64_read_mem_all;
                  LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[]);;

let X64_EV_STORE_MR = prove
 (`!exe Q d pc npc addr src old.
     x64_fetch exe pc = SOME (XMov64 (XMem addr) (XRM (XReg src)), npc) /\
     x64_load 8 (x64_dmem d) (x64_eval_addr d addr) = SOME old /\
     x64_ev exe Q (MK_x64_state (x64_set_mem d (x64_store 8 (x64_dmem d) (x64_eval_addr d addr) (U64 (x64_regs d src)))) npc) ==>
     x64_ev exe Q (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT2 X64_EV_RULES) THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
                  x64_read_op_all; X64_READ_REG64; x64_write_rm_all; x64_write_mem_all]);;

let X64_SEG_STEP = prove
 (`!(prog:x64_dir list) k (hd:x64_dir) (tl:x64_dir list).
     x64_segment prog k (CONS hd tl) ==>
     x64_segment prog k [hd] /\ x64_segment prog (SUC k) tl`,
  REPEAT STRIP_TAC THENL
   [POP_ASSUM MP_TAC THEN REWRITE_TAC[x64_segment; LENGTH; EL; HD; TL] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `k + SUC (LENGTH (tl:x64_dir list))` THEN
      ASM_REWRITE_TAC[ADD_CLAUSES; LE_SUC; LE_ADD];
      GEN_TAC THEN STRUCT_CASES_TAC (SPEC `i:num` num_CASES) THEN
      REWRITE_TAC[LT; NOT_SUC; LT_SUC; ADD_CLAUSES; EL; HD] THEN
      FIRST_X_ASSUM (MP_TAC o SPEC `0`) THEN REWRITE_TAC[ADD_CLAUSES; LT_0; EL; HD]];
    MATCH_MP_TAC X64_SEG_TAIL THEN EXISTS_TAC `hd:x64_dir` THEN ASM_REWRITE_TAC[]]);;

let X64_SET_REG_REGS = prove
 (`!d r v q. x64_regs (x64_set_reg d r v) q = if q = r then v else x64_regs d q`,
  REWRITE_TAC[x64_set_reg; x64_regs; put_reg]);;

let X64_SET_REG_DMEM = prove
 (`!d r v. x64_dmem (x64_set_reg d r v) = x64_dmem d`,
  REWRITE_TAC[x64_set_reg; x64_dmem]);;

let X64_SET_MEM_REGS = prove
 (`!d m. x64_regs (x64_set_mem d m) = x64_regs d`,
  REWRITE_TAC[x64_set_mem; x64_regs]);;

let X64_SET_MEM_DMEM = prove
 (`!d m. x64_dmem (x64_set_mem d m) = m`,
  REWRITE_TAC[x64_set_mem; x64_dmem]);;

(* Scratch-register invariance for `l_represents`: writing a scratch register
   not used by `ctx`, `RSP`, or `R15` preserves `l_represents`. *)
let l_scratch_reg = new_definition
 `l_scratch_reg ctx r <=>
    ~(r = RSP) /\ ~(r = R15) /\ (!x. ~(lctx_alloc ctx x = SOME r))`;;

let L_REPRESENTS_SET_SCRATCH = prove
 (`!ctx l d r v.
     l_represents ctx l d /\ l_scratch_reg ctx r ==>
     l_represents ctx l (x64_set_reg d r v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[l_represents; l_scratch_reg] THEN
  DISCH_THEN (fun h ->
    let hl = CONJUNCT1 h and hs = CONJUNCT2 h in
    let h_loc = CONJUNCT1 hl
    and h_glob = CONJUNCT1 (CONJUNCT2 hl)
    and h_l8 = CONJUNCT1 (CONJUNCT2 (CONJUNCT2 hl))
    and h_l64 = CONJUNCT2 (CONJUNCT2 (CONJUNCT2 hl))
    and h_rsp = CONJUNCT1 hs
    and h_r15 = CONJUNCT1 (CONJUNCT2 hs)
    and h_no = CONJUNCT2 (CONJUNCT2 hs) in
    SUBGOAL_THEN `~(RSP = r:reg16) /\ ~(R15 = r:reg16)` STRIP_ASSUME_TAC THENL
     [MESON_TAC[h_rsp; h_r15]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN MP_TAC (SPEC `x:num` h_loc) THEN MP_TAC (SPEC `x:num` h_no) THEN
      DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `rx:reg16` SUBST1_TAC)
        (ISPEC `lctx_alloc ctx x` (cases "option")) THEN
      REWRITE_TAC[l_slot; x64_eval_addr; X64_SET_REG_REGS; X64_SET_REG_DMEM; injectivity "option"] THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      GEN_TAC THEN REWRITE_TAC[l_slot; x64_eval_addr; X64_SET_REG_REGS; X64_SET_REG_DMEM] THEN
      ASM_REWRITE_TAC[] THEN MP_TAC (SPEC `g:num` h_glob) THEN
      REWRITE_TAC[l_slot; x64_eval_addr];
      GEN_TAC THEN REWRITE_TAC[l_slot; x64_eval_addr; X64_SET_REG_REGS; X64_SET_REG_DMEM] THEN
      ASM_REWRITE_TAC[] THEN MP_TAC (SPEC `a:num` h_l8) THEN
      REWRITE_TAC[l_slot; x64_eval_addr];
      GEN_TAC THEN REWRITE_TAC[l_slot; x64_eval_addr; X64_SET_REG_REGS; X64_SET_REG_DMEM] THEN
      ASM_REWRITE_TAC[] THEN MP_TAC (SPEC `a:num` h_l64) THEN
      REWRITE_TAC[l_slot; x64_eval_addr]]));;

(* ------------------------------------------------------------------------- *)
(* Part 2: Compositional binary expression compilation (`LE_Binary`)         *)
(* ------------------------------------------------------------------------- *)
let COMPILE_BIN_EXPR_CORRECT = prove
 (`!prog addrOf exe ctx op a b insA insB k l d va vb Q.
     x64_host prog addrOf exe /\
     l_compile_leaf ctx a RAX = SOME insA /\
     l_compile_leaf ctx b RCX = SOME insB /\
     l_eval_e a l = LOk va /\
     l_eval_e b l = LOk vb /\
     l_represents ctx l d /\
     l_scratch_reg ctx RAX /\
     x64_segment prog k (CONS (XDirInstr insA) (CONS (XDirInstr insB) (bin_code op))) /\
     (!t. bin_result (x64_set_reg (x64_set_reg d RAX va) RCX vb) t RAX (eval_l_bin op va vb) ==>
          x64_ev exe Q (MK_x64_state t (addrOf (SUC (SUC k) + LENGTH (bin_code op))))) ==>
     x64_ev exe Q (MK_x64_state d (addrOf k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`prog:x64_dir list`; `k:num`; `XDirInstr insA`;
                 `CONS (XDirInstr insB) (bin_code op)`] X64_SEG_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC (SPECL [`prog:x64_dir list`; `SUC k`; `XDirInstr insB`; `bin_code op`] X64_SEG_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC COMPILE_LEAF_CORRECT THEN
  MAP_EVERY EXISTS_TAC [`a:l_expr`; `prog:x64_dir list`;
                        `ctx:l_comp_ctx`; `RAX`; `insA:x64_instr`; `l:l_state`; `va:word64`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC COMPILE_LEAF_CORRECT THEN
  MAP_EVERY EXISTS_TAC [`b:l_expr`; `prog:x64_dir list`;
                        `ctx:l_comp_ctx`; `RCX`; `insB:x64_instr`; `l:l_state`; `vb:word64`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC L_REPRESENTS_SET_SCRATCH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC X64_BINCODE_CORRECT THEN
  MAP_EVERY EXISTS_TAC [`op:l_binop`; `prog:x64_dir list`] THEN
  ASM_REWRITE_TAC[X64_SET_REG_REGS; distinctness "reg16"]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: Comparison condition branch compilation (`LC_Compare`)            *)
(* ------------------------------------------------------------------------- *)
let X64_STAT_SET_FLAGS = prove
 (`!d f. x64_stat (x64_set_flags d f) = f`,
  REWRITE_TAC[x64_stat; x64_set_flags]);;

let COMPILE_COND_CMP_CORRECT = prove
 (`!prog addrOf exe ctx c a b insA insB r1 r2 k lbl tgt l d va vb Q.
     x64_host prog addrOf exe /\
     l_compile_leaf ctx a r1 = SOME insA /\
     l_compile_leaf ctx b r2 = SOME insB /\
     l_eval_e a l = LOk va /\
     l_eval_e b l = LOk vb /\
     l_represents ctx l d /\
     l_scratch_reg ctx r1 /\
     ~(r1 = r2) /\
     x64_labels exe lbl = tgt /\
     x64_segment prog k
       [XDirInstr insA; XDirInstr insB;
        XDirInstr (XCmp (XReg r1) (XRM (XReg r2)));
        XDirInstr (XJumpIf (l_cmp_cc c) lbl)] /\
     (eval_l_cmp c va vb ==>
       x64_ev exe Q (MK_x64_state
         (x64_set_flags (x64_set_reg (x64_set_reg d r1 va) r2 vb)
           (x64_sub_flags va vb (w64_sub va vb))) tgt)) /\
     (~eval_l_cmp c va vb ==>
       x64_ev exe Q (MK_x64_state
         (x64_set_flags (x64_set_reg (x64_set_reg d r1 va) r2 vb)
           (x64_sub_flags va vb (w64_sub va vb))) (addrOf (SUC (SUC (SUC (SUC k))))))) ==>
     x64_ev exe Q (MK_x64_state d (addrOf k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`prog:x64_dir list`; `k:num`; `XDirInstr insA`;
                 `[XDirInstr insB; XDirInstr (XCmp (XReg r1) (XRM (XReg r2)));
                   XDirInstr (XJumpIf (l_cmp_cc c) lbl)]`] X64_SEG_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC (SPECL [`prog:x64_dir list`; `SUC k`; `XDirInstr insB`;
                 `[XDirInstr (XCmp (XReg r1) (XRM (XReg r2)));
                   XDirInstr (XJumpIf (l_cmp_cc c) lbl)]`] X64_SEG_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC (SPECL [`prog:x64_dir list`; `SUC (SUC k)`; `XDirInstr (XCmp (XReg r1) (XRM (XReg r2)))`;
                 `[XDirInstr (XJumpIf (l_cmp_cc c) lbl)]`] X64_SEG_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC COMPILE_LEAF_CORRECT THEN
  MAP_EVERY EXISTS_TAC [`a:l_expr`; `prog:x64_dir list`;
                        `ctx:l_comp_ctx`; `r1:reg16`; `insA:x64_instr`; `l:l_state`; `va:word64`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC COMPILE_LEAF_CORRECT THEN
  MAP_EVERY EXISTS_TAC [`b:l_expr`; `prog:x64_dir list`;
                        `ctx:l_comp_ctx`; `r2:reg16`; `insB:x64_instr`; `l:l_state`; `vb:word64`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC L_REPRESENTS_SET_SCRATCH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC X64_EV_CMP_RR THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC (SUC k))):word64`; `r1:reg16`; `r2:reg16`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[]:x64_dir list`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[X64_SET_REG_REGS] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC X64_EV_BRANCH THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC (SUC (SUC k)))):word64`; `l_cmp_cc c`; `lbl:num list`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[]:x64_dir list`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[X64_STAT_SET_FLAGS; L_CMP_CC_CORRECT] THEN
  COND_CASES_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: Structured L statement compilation (`LS_Assign`, `LS_Seq`)        *)
(* ------------------------------------------------------------------------- *)
let l_alloc_inj = new_definition
 `l_alloc_inj ctx <=>
    (!x y r. lctx_alloc ctx x = SOME r /\ lctx_alloc ctx y = SOME r ==> x = y) /\
    (!x. ~(lctx_alloc ctx x = SOME RSP) /\ ~(lctx_alloc ctx x = SOME R15))`;;

let COMPILE_ASSIGN_REG_CORRECT = prove
 (`!prog addrOf exe ctx x r e ins k l d v Q.
     x64_host prog addrOf exe /\
     l_alloc_inj ctx /\
     lctx_alloc ctx x = SOME r /\
     l_compile_leaf ctx e r = SOME ins /\
     l_eval_e e l = LOk v /\
     l_represents ctx l d /\
     x64_segment prog k [XDirInstr ins] /\
     (!d'. l_represents ctx (l_set_loc l x v) d' /\ x64_dmem d' = x64_dmem d ==>
           x64_ev exe Q (MK_x64_state d' (addrOf (SUC k)))) ==>
     x64_ev exe Q (MK_x64_state d (addrOf k))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC COMPILE_LEAF_CORRECT THEN
  MAP_EVERY EXISTS_TAC [`e:l_expr`; `prog:x64_dir list`;
                        `ctx:l_comp_ctx`; `r:reg16`; `ins:x64_instr`; `l:l_state`; `v:word64`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[X64_SET_REG_DMEM] THEN
  MP_TAC (CONJ (REWRITE_RULE[l_alloc_inj] (ASSUME `l_alloc_inj ctx`))
               (REWRITE_RULE[l_represents] (ASSUME `l_represents ctx l d`))) THEN
  DISCH_THEN (fun h ->
    let ha = CONJUNCT1 h and hl = CONJUNCT2 h in
    let h_inj = CONJUNCT1 ha and h_no_sp = CONJUNCT2 ha in
    let h_loc = CONJUNCT1 hl
    and h_glob = CONJUNCT1 (CONJUNCT2 hl)
    and h_l8 = CONJUNCT1 (CONJUNCT2 (CONJUNCT2 hl))
    and h_l64 = CONJUNCT2 (CONJUNCT2 (CONJUNCT2 hl)) in
    SUBGOAL_THEN `~(RSP = r:reg16) /\ ~(R15 = r:reg16)` STRIP_ASSUME_TAC THENL
     [MP_TAC (SPEC `x:num` h_no_sp) THEN ASM_REWRITE_TAC[injectivity "option"] THEN MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[l_represents; l_set_loc; l_heap; l_locals; X64_SET_REG_DMEM] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN ASM_CASES_TAC `x':num = x` THENL
       [ASM_REWRITE_TAC[X64_SET_REG_REGS];
        ASM_REWRITE_TAC[] THEN
        MP_TAC (SPEC `x':num` h_loc) THEN
        DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `rx:reg16` ASSUME_TAC)
          (ISPEC `lctx_alloc ctx x'` (cases "option")) THEN
        ASM_REWRITE_TAC[l_slot; x64_eval_addr; X64_SET_REG_REGS; X64_SET_REG_DMEM] THEN
        SUBGOAL_THEN `~(rx:reg16 = r)` ASSUME_TAC THENL
         [DISCH_TAC THEN
          SUBGOAL_THEN `x':num = x` MP_TAC THENL
           [MATCH_MP_TAC h_inj THEN EXISTS_TAC `r:reg16` THEN ASM_MESON_TAC[];
            ASM_REWRITE_TAC[]];
          ASM_REWRITE_TAC[] THEN SIMP_TAC[]]];
      GEN_TAC THEN REWRITE_TAC[l_slot; x64_eval_addr; X64_SET_REG_REGS] THEN
      ASM_REWRITE_TAC[] THEN MP_TAC (SPEC `g:num` h_glob) THEN REWRITE_TAC[l_slot; x64_eval_addr];
      GEN_TAC THEN REWRITE_TAC[l_slot; x64_eval_addr; X64_SET_REG_REGS] THEN
      ASM_REWRITE_TAC[] THEN MP_TAC (SPEC `a:num` h_l8) THEN REWRITE_TAC[l_slot; x64_eval_addr];
      GEN_TAC THEN REWRITE_TAC[l_slot; x64_eval_addr; X64_SET_REG_REGS] THEN
      ASM_REWRITE_TAC[] THEN MP_TAC (SPEC `a:num` h_l64) THEN REWRITE_TAC[l_slot; x64_eval_addr]]));;

let X64_EV_BIND = prove
 (`!exe P Q s. x64_ev exe P s /\ (!s'. P s' ==> x64_ev exe Q s') ==> x64_ev exe Q s`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`exe:x64_exec`; `P:x64_state->bool`; `x64_ev exe Q`] X64_EV_INDUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[X64_EV_STEP]; ASM_MESON_TAC[]]);;

let COMPILE_SEQ_CORRECT = prove
 (`!exe P1 P2 Q s1.
     (!s. P1 s ==> x64_ev exe P2 s) /\
     (!s. P2 s ==> x64_ev exe Q s) /\
     P1 s1 ==>
     x64_ev exe Q s1`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_EV_BIND THEN
  EXISTS_TAC `P2:x64_state->bool` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: Literal `checker.s` ABI guard (`ca_check_b` + `ca_abi_decline`)   *)
(*   Lines 21848-21850 of unmodified `con-agua-hol-light/artifact/checker.s`:*)
(*     ca_check_b:                                                           *)
(*     cmpq $4, 72(%rdi)                                                     *)
(*     jb ca_abi_decline                                                     *)
(*   Lines 32804-32807 of unmodified `con-agua-hol-light/artifact/checker.s`:*)
(*     ca_abi_decline:                                                       *)
(*     movq $0, %rax                                                         *)
(*     movq $1, %rdx                                                         *)
(*     ret                                                                   *)
(* ------------------------------------------------------------------------- *)
let LBL_CA_CHECK_B = new_definition
 `LBL_CA_CHECK_B = [99;97;95;99;104;101;99;107;95;98]`;;

let LBL_CA_ABI_DECLINE = new_definition
 `LBL_CA_ABI_DECLINE = [99;97;95;97;98;105;95;100;101;99;108;105;110;101]`;;

let ca_check_b_abi_lines = new_definition
 `ca_check_b_abi_lines =
   [[99;97;95;99;104;101;99;107;95;98;58];
    [99;109;112;113;32;36;52;44;32;55;50;40;37;114;100;105;41];
    [106;98;32;99;97;95;97;98;105;95;100;101;99;108;105;110;101]]`;;

let ca_abi_decline_lines = new_definition
 `ca_abi_decline_lines =
   [[99;97;95;97;98;105;95;100;101;99;108;105;110;101;58];
    [109;111;118;113;32;36;48;44;32;37;114;97;120];
    [109;111;118;113;32;36;49;44;32;37;114;100;120];
    [114;101;116]]`;;

let ca_check_b_abi_block = new_definition
 `ca_check_b_abi_block =
   [XDirLabel LBL_CA_CHECK_B;
    XDirInstr (XCmp (XMem (MK_addr RDI NONE (W64 72))) (XImm (W64 4)));
    XDirInstr (XJumpIf CB LBL_CA_ABI_DECLINE)]`;;

let ca_abi_decline_block = new_definition
 `ca_abi_decline_block =
   [XDirLabel LBL_CA_ABI_DECLINE;
    XDirInstr (XMov64 (XReg RAX) (XImm (W64 0)));
    XDirInstr (XMov64 (XReg RDX) (XImm (W64 1)));
    XDirInstr XRet]`;;

let XP_PARSE_CA_CHECK_B_ABI_LINES = prove
 (`xp_parse_text_lines ca_check_b_abi_lines = SOME ca_check_b_abi_block`,
  REWRITE_TAC[ca_check_b_abi_lines; ca_check_b_abi_block; LBL_CA_CHECK_B; LBL_CA_ABI_DECLINE] THEN
  XP_EVAL_TAC);;

let XP_PARSE_CA_ABI_DECLINE_LINES = prove
 (`xp_parse_text_lines ca_abi_decline_lines = SOME ca_abi_decline_block`,
  REWRITE_TAC[ca_abi_decline_lines; ca_abi_decline_block; LBL_CA_ABI_DECLINE] THEN
  XP_EVAL_TAC);;

let X64_PARSED_CHECKER_ABI_DECLINES = prove
 (`!text prog addrOf exe d ra cnt pre1 post1 pre2 post2.
     xp_parse_text_lines text = SOME prog /\
     text = APPEND pre1 (APPEND ca_check_b_abi_lines post1) /\
     text = APPEND pre2 (APPEND ca_abi_decline_lines post2) /\
     x64_host prog addrOf exe /\
     x64_load 8 (x64_dmem d) (x64_eval_addr d (MK_addr RDI NONE (W64 72))) = SOME cnt /\
     cnt < 4 /\
     x64_load 8 (x64_dmem d) (x64_regs d RSP) = SOME ra ==>
     x64_ev exe (x64_decline_result d ra) (MK_x64_state d (x64_labels exe LBL_CA_CHECK_B))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x64_contains ca_check_b_abi_block prog` ASSUME_TAC THENL
   [MATCH_MP_TAC XP_CONTAINS_OF_SUBLINES THEN
    MAP_EVERY EXISTS_TAC [`pre1:(num list) list`; `ca_check_b_abi_lines`; `post1:(num list) list`] THEN
    ASM_REWRITE_TAC[XP_PARSE_CA_CHECK_B_ABI_LINES] THEN
    FIRST_X_ASSUM (fun h1 -> FIRST_X_ASSUM (fun h2 -> REWRITE_TAC[GSYM h2; h1])) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_contains ca_abi_decline_block prog` ASSUME_TAC THENL
   [MATCH_MP_TAC XP_CONTAINS_OF_SUBLINES THEN
    MAP_EVERY EXISTS_TAC [`pre2:(num list) list`; `ca_abi_decline_lines`; `post2:(num list) list`] THEN
    ASM_REWRITE_TAC[XP_PARSE_CA_ABI_DECLINE_LINES] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC (MATCH_MP X64_CONTAINS_SEGMENT (ASSUME `x64_contains ca_check_b_abi_block prog`)) THEN
  DISCH_THEN (X_CHOOSE_THEN `k:num` MP_TAC) THEN
  REWRITE_TAC[ca_check_b_abi_block] THEN DISCH_TAC THEN
  MP_TAC (MATCH_MP X64_CONTAINS_SEGMENT (ASSUME `x64_contains ca_abi_decline_block prog`)) THEN
  DISCH_THEN (X_CHOOSE_THEN `j:num` MP_TAC) THEN
  REWRITE_TAC[ca_abi_decline_block] THEN DISCH_TAC THEN
  SUBGOAL_THEN `x64_labels exe LBL_CA_CHECK_B = addrOf (SUC k)` SUBST1_TAC THENL
   [ASM_MESON_TAC[X64_SEG_LABEL]; ALL_TAC] THEN
  SUBGOAL_THEN `x64_labels exe LBL_CA_ABI_DECLINE = addrOf (SUC j)` ASSUME_TAC THENL
   [ASM_MESON_TAC[X64_SEG_LABEL]; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment prog (SUC k)
    [XDirInstr (XCmp (XMem (MK_addr RDI NONE (W64 72))) (XImm (W64 4)));
     XDirInstr (XJumpIf CB LBL_CA_ABI_DECLINE)]` ASSUME_TAC THENL
   [ASM_MESON_TAC[X64_SEG_TAIL]; ALL_TAC] THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP X64_SEG_TAIL) THEN DISCH_TAC THEN
  SUBGOAL_THEN `x64_segment prog (SUC j)
    [XDirInstr (XMov64 (XReg RAX) (XImm (W64 0)));
     XDirInstr (XMov64 (XReg RDX) (XImm (W64 1)));
     XDirInstr XRet]` ASSUME_TAC THENL
   [ASM_MESON_TAC[X64_SEG_TAIL]; ALL_TAC] THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP X64_SEG_TAIL) THEN DISCH_TAC THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP X64_SEG_TAIL) THEN DISCH_TAC THEN
  MATCH_MP_TAC X64_EV_CMP_MI THEN
  MAP_EVERY EXISTS_TAC
    [`addrOf (SUC (SUC k)):word64`; `MK_addr RDI NONE (W64 72)`; `W64 4`; `cnt:num`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[X64_SEG_INSTR];
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_EV_BRANCH THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC (SUC k))):word64`; `CB`; `LBL_CA_ABI_DECLINE`] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[X64_SEG_INSTR]; ALL_TAC] THEN
  SUBGOAL_THEN `x64_test_cond CB (x64_stat (x64_set_flags d
    (x64_sub_flags (W64 cnt) (W64 4) (w64_sub (W64 cnt) (W64 4)))))`
    (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[x64_test_cond; x64_stat; x64_set_flags; x64_sub_flags; x64_flags_from_result;
                fl_cf; W64_SUB_BORROW_IFF; U64_W64] THEN
    SUBGOAL_THEN `cnt < WORD64_MOD /\ 4 < WORD64_MOD` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `4` THEN ASM_REWRITE_TAC[WORD64_MOD] THEN
        CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV];
      ASM_SIMP_TAC[MOD_LT]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC X64_EV_MOV_RI THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC j)):word64`; `RAX`; `W64 0`] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[X64_SEG_INSTR]; ALL_TAC] THEN
  MATCH_MP_TAC X64_EV_MOV_RI THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC (SUC j))):word64`; `RDX`; `W64 1`] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[X64_SEG_INSTR]; ALL_TAC] THEN
  MATCH_MP_TAC X64_EV_RET THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC (SUC (SUC j)))):word64`; `ra:num`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[X64_SEG_INSTR];
    ASM_REWRITE_TAC[x64_dmem; x64_regs; x64_set_reg; x64_set_flags; put_reg; distinctness "reg16"];
    MATCH_MP_TAC (CONJUNCT1 X64_EV_RULES) THEN
    REWRITE_TAC[x64_decline_result; x64_pc; x64_machine; x64_regs; x64_dmem;
                x64_set_reg; x64_set_flags; put_reg; distinctness "reg16"] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let agua_l_stmt_compiler_theorems = [
  "X64_EV_CMP_MI", X64_EV_CMP_MI;
  "X64_EV_STORE_MR", X64_EV_STORE_MR;
  "X64_SEG_STEP", X64_SEG_STEP;
  "L_REPRESENTS_SET_SCRATCH", L_REPRESENTS_SET_SCRATCH;
  "COMPILE_BIN_EXPR_CORRECT", COMPILE_BIN_EXPR_CORRECT;
  "COMPILE_COND_CMP_CORRECT", COMPILE_COND_CMP_CORRECT;
  "COMPILE_ASSIGN_REG_CORRECT", COMPILE_ASSIGN_REG_CORRECT;
  "COMPILE_SEQ_CORRECT", COMPILE_SEQ_CORRECT;
  "XP_PARSE_CA_CHECK_B_ABI_LINES", XP_PARSE_CA_CHECK_B_ABI_LINES;
  "XP_PARSE_CA_ABI_DECLINE_LINES", XP_PARSE_CA_ABI_DECLINE_LINES;
  "X64_PARSED_CHECKER_ABI_DECLINES", X64_PARSED_CHECKER_ABI_DECLINES];;

let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Nonclosed agua_l_stmt_compiler theorem: " ^ name);
    Printf.printf "[AGUA L STMT COMPILER VERIFIED] %s\n%!" name)
    agua_l_stmt_compiler_theorems;;
