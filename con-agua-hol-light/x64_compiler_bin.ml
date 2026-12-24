(* ========================================================================= *)
(* x64_compiler_bin.ml: Faithful HOL Light port of `X64CompilerBin.v` /      *)
(* `ConAgua/Compiler/Compile.lean` (binInstr / binCode lowering).            *)
(*                                                                           *)
(* Proves correctness of all 9 L binary operator lowerings (`BAdd`, `BSub`,  *)
(* `BMul`, `BAnd`, `BOr`, `BXor`, `BShl`, `BShr`, `BMulHi`) directly         *)
(* against `x64_interp_all` and `x64_ev` on fixed-width `word64` registers   *)
(* and byte-addressed memory, with zero extra axioms.                        *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;

let l_binop_INDUCT, l_binop_RECURSION = define_type
  "l_binop = BAdd | BSub | BMul | BAnd | BOr | BXor | BShl | BShr | BMulHi";;

let eval_l_bin = new_recursive_definition l_binop_RECURSION
 `(eval_l_bin BAdd   a b = w64_add a b) /\
  (eval_l_bin BSub   a b = w64_sub a b) /\
  (eval_l_bin BMul   a b = w64_mul a b) /\
  (eval_l_bin BAnd   a b = w64_and a b) /\
  (eval_l_bin BOr    a b = w64_or a b) /\
  (eval_l_bin BXor   a b = w64_xor a b) /\
  (eval_l_bin BShl   a b = w64_shl a b) /\
  (eval_l_bin BShr   a b = w64_shr a b) /\
  (eval_l_bin BMulHi a b = w64_mulhi a b)`;;

let bin_instr = new_recursive_definition l_binop_RECURSION
 `(bin_instr BAdd   = XBin XAdd (XReg RAX) (XRM (XReg RCX))) /\
  (bin_instr BSub   = XBin XSub (XReg RAX) (XRM (XReg RCX))) /\
  (bin_instr BMul   = XIMul RAX (XRM (XReg RCX))) /\
  (bin_instr BAnd   = XBin XAnd (XReg RAX) (XRM (XReg RCX))) /\
  (bin_instr BOr    = XBin XOr  (XReg RAX) (XRM (XReg RCX))) /\
  (bin_instr BXor   = XBin XXor (XReg RAX) (XRM (XReg RCX))) /\
  (bin_instr BShl   = XShift XShl (XReg RAX) XCLow) /\
  (bin_instr BShr   = XShift XShr (XReg RAX) XCLow) /\
  (bin_instr BMulHi = XMul (XReg RCX))`;;

let bin_code = new_recursive_definition l_binop_RECURSION
 `(bin_code BAdd   = [XDirInstr (bin_instr BAdd)]) /\
  (bin_code BSub   = [XDirInstr (bin_instr BSub)]) /\
  (bin_code BMul   = [XDirInstr (bin_instr BMul)]) /\
  (bin_code BAnd   = [XDirInstr (bin_instr BAnd)]) /\
  (bin_code BOr    = [XDirInstr (bin_instr BOr)]) /\
  (bin_code BXor   = [XDirInstr (bin_instr BXor)]) /\
  (bin_code BShl   = [XDirInstr (bin_instr BShl)]) /\
  (bin_code BShr   = [XDirInstr (bin_instr BShr)]) /\
  (bin_code BMulHi = [XDirInstr (bin_instr BMulHi); XDirInstr (XMov64 (XReg RAX) (XRM (XReg RDX)))])`;;

let bin_result_reg = new_recursive_definition l_binop_RECURSION
 `(bin_result_reg BAdd   = RAX) /\
  (bin_result_reg BSub   = RAX) /\
  (bin_result_reg BMul   = RAX) /\
  (bin_result_reg BAnd   = RAX) /\
  (bin_result_reg BOr    = RAX) /\
  (bin_result_reg BXor   = RAX) /\
  (bin_result_reg BShl   = RAX) /\
  (bin_result_reg BShr   = RAX) /\
  (bin_result_reg BMulHi = RDX)`;;

let bin_result = new_definition
 `bin_result before after dest value <=>
    x64_regs after dest = value /\
    (!r. ~(r = RAX) /\ ~(r = RDX) ==> x64_regs after r = x64_regs before r) /\
    x64_dmem after = x64_dmem before`;;

let BIN_RESULT_ONE = prove
 (`!s f v. bin_result s (x64_set_reg (x64_set_flags s f) RAX v) RAX v`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bin_result; x64_regs; x64_dmem; x64_set_reg; x64_set_flags; PUT_REG_SAME] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PUT_REG_OTHER]);;

let BIN_RESULT_ONE_NO_FLAGS = prove
 (`!s v. bin_result s (x64_set_reg s RAX v) RAX v`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bin_result; x64_regs; x64_dmem; x64_set_reg; PUT_REG_SAME] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PUT_REG_OTHER]);;

let BIN_RESULT_ONE_FLAGS_AFTER = prove
 (`!s f v. bin_result s (x64_set_flags (x64_set_reg s RAX v) f) RAX v`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bin_result; x64_regs; x64_dmem; x64_set_reg; x64_set_flags; PUT_REG_SAME] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PUT_REG_OTHER]);;

let BIN_RESULT_TWO = prove
 (`!s f lo hi. bin_result s (x64_set_flags (x64_set_reg (x64_set_reg s RAX lo) RDX hi) f) RDX hi`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bin_result; x64_regs; x64_dmem; x64_set_reg; x64_set_flags; PUT_REG_SAME] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PUT_REG_OTHER]);;

let BIN_RESULT_MOVE_HI = prove
 (`!s t v. bin_result s t RDX v ==> bin_result s (x64_set_reg t RAX (x64_regs t RDX)) RAX v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bin_result; x64_regs; x64_dmem; x64_set_reg; PUT_REG_SAME] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PUT_REG_OTHER]);;

let MOD64_W64 = prove
 (`!n. U64 (W64 (n MOD 64)) MOD 64 = n MOD 64`,
  GEN_TAC THEN REWRITE_TAC[U64_W64] THEN
  SUBGOAL_THEN `n MOD 64 < 64` ASSUME_TAC THENL
   [MP_TAC (SPECL [`n:num`; `64`] DIVISION) THEN
    SUBGOAL_THEN `~(64 = 0)` (fun h -> REWRITE_TAC[h] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `n MOD 64 < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `64` THEN
    ASM_REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_SIMP_TAC[MOD_LT]]);;

let W64_SHL_MOD64 = prove
 (`!a b. w64_shl a (W64 (U64 b MOD 64)) = w64_shl a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[w64_shl; MOD64_W64]);;

let W64_SHR_MOD64 = prove
 (`!a b. w64_shr a (W64 (U64 b MOD 64)) = w64_shr a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[w64_shr; MOD64_W64]);;

let W64_SHL_EQ0 = prove
 (`!a b. U64 b MOD 64 = 0 ==> w64_shl a b = a`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[w64_shl; EXP; MULT_CLAUSES; W64_U64]);;

let W64_SHR_EQ0 = prove
 (`!a b. U64 b MOD 64 = 0 ==> w64_shr a b = a`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[w64_shr; EXP; DIV_1; W64_U64]);;

let X64_BININSTR_CORRECT = prove
 (`!op ls npc s next jmp.
     (!t. bin_result s t (bin_result_reg op) (eval_l_bin op (x64_regs s RAX) (x64_regs s RCX)) ==> next t) ==>
     x64_interp_all ls npc (bin_instr op) s next jmp`,
  MATCH_MP_TAC l_binop_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[bin_instr; x64_interp_all; x64_read_op_all; X64_READ_REG64;
              X64_WRITE_REG64; x64_undef_product_all; LET_DEF; LET_END_DEF] THENL
   [(* BAdd *)
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[bin_result_reg; eval_l_bin; BIN_RESULT_ONE];
    (* BSub *)
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[bin_result_reg; eval_l_bin; BIN_RESULT_ONE];
    (* BMul *)
    REPEAT GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[bin_result_reg; eval_l_bin; BIN_RESULT_ONE_FLAGS_AFTER];
    (* BAnd *)
    GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[bin_result_reg; eval_l_bin; BIN_RESULT_ONE];
    (* BOr *)
    GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[bin_result_reg; eval_l_bin; BIN_RESULT_ONE];
    (* BXor *)
    GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[bin_result_reg; eval_l_bin; BIN_RESULT_ONE];
    (* BShl *)
    REWRITE_TAC[x64_shift_count] THEN COND_CASES_TAC THENL
     [REWRITE_TAC[X64_WRITE_REG64] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[bin_result_reg; eval_l_bin] THEN
      ASM_SIMP_TAC[W64_SHL_EQ0; BIN_RESULT_ONE_NO_FLAGS];
      REPEAT GEN_TAC THEN REWRITE_TAC[X64_WRITE_REG64] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[bin_result_reg; eval_l_bin; W64_SHL_MOD64; BIN_RESULT_ONE]];
    (* BShr *)
    REWRITE_TAC[x64_shift_count] THEN COND_CASES_TAC THENL
     [REWRITE_TAC[X64_WRITE_REG64] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[bin_result_reg; eval_l_bin] THEN
      ASM_SIMP_TAC[W64_SHR_EQ0; BIN_RESULT_ONE_NO_FLAGS];
      REPEAT GEN_TAC THEN REWRITE_TAC[X64_WRITE_REG64] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[bin_result_reg; eval_l_bin; W64_SHR_MOD64; BIN_RESULT_ONE]];
    (* BMulHi *)
    REPEAT GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[bin_result_reg; eval_l_bin; w64_mulhi; BIN_RESULT_TWO]]);;

let X64_EV_INSTR = prove
 (`!exe Q d pc npc ins.
     x64_fetch exe pc = SOME (ins, npc) /\
     x64_interp_all (x64_labels exe) npc ins d
       (\d'. x64_ev exe Q (MK_x64_state d' npc))
       (\tgt d'. x64_ev exe Q (MK_x64_state d' tgt)) ==>
     x64_ev exe Q (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT2 X64_EV_RULES) THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine]);;

let X64_BINCODE_CORRECT = prove
 (`!op prog addrOf exe k s Q.
     x64_host prog addrOf exe /\
     x64_segment prog k (bin_code op) /\
     (!t. bin_result s t RAX (eval_l_bin op (x64_regs s RAX) (x64_regs s RCX)) ==>
          x64_ev exe Q (MK_x64_state t (addrOf (k + LENGTH (bin_code op))))) ==>
     x64_ev exe Q (MK_x64_state s (addrOf k))`,
  MATCH_MP_TAC l_binop_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[bin_code; LENGTH; ADD_CLAUSES] THEN STRIP_TAC THENL
   [(* BAdd *)
    MATCH_MP_TAC X64_EV_INSTR THEN EXISTS_TAC `addrOf (SUC k):word64` THEN
    EXISTS_TAC `bin_instr BAdd` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[X64_SEG_INSTR];
      MATCH_MP_TAC X64_BININSTR_CORRECT THEN REWRITE_TAC[bin_result_reg] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    (* BSub *)
    MATCH_MP_TAC X64_EV_INSTR THEN EXISTS_TAC `addrOf (SUC k):word64` THEN
    EXISTS_TAC `bin_instr BSub` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[X64_SEG_INSTR];
      MATCH_MP_TAC X64_BININSTR_CORRECT THEN REWRITE_TAC[bin_result_reg] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    (* BMul *)
    MATCH_MP_TAC X64_EV_INSTR THEN EXISTS_TAC `addrOf (SUC k):word64` THEN
    EXISTS_TAC `bin_instr BMul` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[X64_SEG_INSTR];
      MATCH_MP_TAC X64_BININSTR_CORRECT THEN REWRITE_TAC[bin_result_reg] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    (* BAnd *)
    MATCH_MP_TAC X64_EV_INSTR THEN EXISTS_TAC `addrOf (SUC k):word64` THEN
    EXISTS_TAC `bin_instr BAnd` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[X64_SEG_INSTR];
      MATCH_MP_TAC X64_BININSTR_CORRECT THEN REWRITE_TAC[bin_result_reg] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    (* BOr *)
    MATCH_MP_TAC X64_EV_INSTR THEN EXISTS_TAC `addrOf (SUC k):word64` THEN
    EXISTS_TAC `bin_instr BOr` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[X64_SEG_INSTR];
      MATCH_MP_TAC X64_BININSTR_CORRECT THEN REWRITE_TAC[bin_result_reg] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    (* BXor *)
    MATCH_MP_TAC X64_EV_INSTR THEN EXISTS_TAC `addrOf (SUC k):word64` THEN
    EXISTS_TAC `bin_instr BXor` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[X64_SEG_INSTR];
      MATCH_MP_TAC X64_BININSTR_CORRECT THEN REWRITE_TAC[bin_result_reg] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    (* BShl *)
    MATCH_MP_TAC X64_EV_INSTR THEN EXISTS_TAC `addrOf (SUC k):word64` THEN
    EXISTS_TAC `bin_instr BShl` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[X64_SEG_INSTR];
      MATCH_MP_TAC X64_BININSTR_CORRECT THEN REWRITE_TAC[bin_result_reg] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    (* BShr *)
    MATCH_MP_TAC X64_EV_INSTR THEN EXISTS_TAC `addrOf (SUC k):word64` THEN
    EXISTS_TAC `bin_instr BShr` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[X64_SEG_INSTR];
      MATCH_MP_TAC X64_BININSTR_CORRECT THEN REWRITE_TAC[bin_result_reg] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    (* BMulHi: mul rcx; mov rax, rdx *)
    MATCH_MP_TAC X64_EV_INSTR THEN EXISTS_TAC `addrOf (SUC k):word64` THEN
    EXISTS_TAC `bin_instr BMulHi` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[X64_SEG_INSTR];
      MATCH_MP_TAC X64_BININSTR_CORRECT THEN REWRITE_TAC[bin_result_reg] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC X64_EV_MOV_RR THEN
      MAP_EVERY EXISTS_TAC [`addrOf (SUC (SUC k)):word64`; `RAX`; `RDX`] THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[X64_SEG_TAIL; X64_SEG_INSTR];
        FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC BIN_RESULT_MOVE_HI THEN
        ASM_REWRITE_TAC[]]]]);;

let x64_compiler_bin_theorems = [
  "X64_BININSTR_CORRECT", X64_BININSTR_CORRECT;
  "X64_BINCODE_CORRECT", X64_BINCODE_CORRECT];;

let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("Nonclosed x64_compiler_bin theorem: " ^ name);
    Printf.printf "[X64 COMPILER BIN VERIFIED] %s\n%!" name)
    x64_compiler_bin_theorems;;
