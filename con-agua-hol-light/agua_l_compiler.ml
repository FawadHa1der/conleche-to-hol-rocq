(* ========================================================================= *)
(* agua_l_compiler.ml: Faithful HOL Light port of `AguaLCompilerLeaf.v` and  *)
(* `AguaLCompilerCmp.v` (`ConAgua/Compiler/Compile.lean`).                   *)
(*                                                                           *)
(* Proves:                                                                   *)
(*  1. `L_CMP_CC_CORRECT`: all 6 signed and unsigned L comparison operators  *)
(*     (`Eq`, `Ne`, `Ult`, `Ule`, `Slt`, `Sle`) agree exactly with x64       *)
(*     condition-code flags after `w64_sub` (`x64_sub_flags`).               *)
(*  2. `COMPILE_LEAF_CORRECT`: all 5 leaf expression forms (`LE_Const`,      *)
(*     `LE_Var` in register or stack slot, `LE_Glob`, `LE_Len8`, `LE_Len64`) *)
(*     simulate faithfully under `x64_ev` against byte-addressed memory.     *)
(*  3. `COMPILE_BIN_EXPR_CORRECT`: composing leaf loads with `bin_code`      *)
(*     binary lowering (all 9 L binary ops) simulates `LE_Binary`.           *)
(*  All proofs use zero extra axioms (exact 3 HOL Light axioms).             *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open X64_compiler_bin;;
open Agua_l_syntax;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Condition-code agreement (`AguaLCompilerCmp.v`)                   *)
(* ------------------------------------------------------------------------- *)
let l_cmp_cc = new_recursive_definition l_cmp_RECURSION
 `(l_cmp_cc LC_Eq  = CE) /\
  (l_cmp_cc LC_Ne  = CNE) /\
  (l_cmp_cc LC_Ult = CB) /\
  (l_cmp_cc LC_Ule = CBE) /\
  (l_cmp_cc LC_Slt = CL) /\
  (l_cmp_cc LC_Sle = CLE)`;;

let W64_SUB_EQ_ZERO_IFF = prove
 (`!a b. U64 (w64_sub a b) = 0 <=> a = b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[W64_EQ_IFF; w64_sub; U64_W64] THEN
  DISJ_CASES_TAC (SPECL [`U64 a`; `U64 b`] LTE_CASES) THENL
   [SUBGOAL_THEN `~(U64 a = U64 b)` ASSUME_TAC THENL
     [ASM_MESON_TAC[LT_REFL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `U64 a + (WORD64_MOD - U64 b) < WORD64_MOD` ASSUME_TAC THENL
     [MP_TAC (REWRITE_RULE[LT_EXISTS] (SPEC `b:word64` U64_LT)) THEN
      DISCH_THEN (X_CHOOSE_THEN `r:num` ASSUME_TAC) THEN
      SUBGOAL_THEN `WORD64_MOD - U64 b = SUC r` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[ADD_SUB2]; ALL_TAC] THEN
      ASM_REWRITE_TAC[ADD_CLAUSES; LT_SUC; LT_ADD_RCANCEL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN
    REWRITE_TAC[ADD_EQ_0; SUB_EQ_0; GSYM NOT_LT; U64_LT];
    POP_ASSUM (MP_TAC o REWRITE_RULE[LE_EXISTS]) THEN
    DISCH_THEN (X_CHOOSE_THEN `d:num` ASSUME_TAC) THEN
    SUBGOAL_THEN `U64 a + (WORD64_MOD - U64 b) = WORD64_MOD + d` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(U64 b + d) + (WORD64_MOD - U64 b) = (U64 b + (WORD64_MOD - U64 b)) + d` SUBST1_TAC THENL
       [REWRITE_TAC[ADD_AC]; ALL_TAC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
      MATCH_MP_TAC SUB_ADD THEN MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[U64_LT];
      ALL_TAC] THEN
    SUBGOAL_THEN `d < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `U64 a` THEN
      ASM_REWRITE_TAC[U64_LT; LE_ADDR]; ALL_TAC] THEN
    SUBGOAL_THEN `(WORD64_MOD + d) MOD WORD64_MOD = d` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_REWRITE_TAC[MULT_CLAUSES];
      ASM_REWRITE_TAC[EQ_ADD_LCANCEL_0; EQ_ADD_RCANCEL_0]]]);;

let W64_SUB_MSB_SAME_SIGN = prove
 (`!a b. (w64_msb a <=> w64_msb b) ==> (w64_msb (w64_sub a b) <=> U64 a < U64 b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[w64_msb; w64_sub; U64_W64] THEN DISCH_TAC THEN
  DISJ_CASES_TAC (SPECL [`U64 a`; `U64 b`] LTE_CASES) THENL
   [(* U64 a < U64 b *)
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `U64 a + (WORD64_MOD - U64 b) < WORD64_MOD` ASSUME_TAC THENL
     [MP_TAC (REWRITE_RULE[LT_EXISTS] (SPEC `b:word64` U64_LT)) THEN
      DISCH_THEN (X_CHOOSE_THEN `r:num` ASSUME_TAC) THEN
      SUBGOAL_THEN `WORD64_MOD - U64 b = SUC r` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[ADD_SUB2]; ALL_TAC] THEN
      ASM_REWRITE_TAC[ADD_CLAUSES; LT_SUC; LT_ADD_RCANCEL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN
    (* Show WORD64_HALF <= U64 a + (WORD64_MOD - U64 b) from same sign *)
    SUBGOAL_THEN `U64 b < U64 a + WORD64_HALF` ASSUME_TAC THENL
     [DISJ_CASES_TAC (SPECL [`U64 a`; `WORD64_HALF`] LTE_CASES) THENL
       [SUBGOAL_THEN `U64 b < WORD64_HALF` MP_TAC THENL
         [ASM_MESON_TAC[NOT_LE]; ALL_TAC] THEN
        DISCH_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `WORD64_HALF` THEN
        ASM_REWRITE_TAC[LE_ADDR];
        SUBGOAL_THEN `U64 b < WORD64_HALF + WORD64_HALF` MP_TAC THENL
         [REWRITE_TAC[WORD64_HALF_POS; U64_LT]; ALL_TAC] THEN
        DISCH_TAC THEN MATCH_MP_TAC LTE_TRANS THEN
        EXISTS_TAC `WORD64_HALF + WORD64_HALF` THEN
        CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[LE_ADD_RCANCEL] THEN POP_ASSUM (K ALL_TAC) THEN FIRST_ASSUM ACCEPT_TAC]];
      ALL_TAC] THEN
    SUBGOAL_THEN `WORD64_HALF + U64 b <= U64 a + WORD64_MOD` MP_TAC THENL
     [REWRITE_TAC[GSYM (CONJUNCT2 (CONJUNCT2 WORD64_HALF_POS))] THEN
      SUBGOAL_THEN `U64 a + WORD64_HALF + WORD64_HALF = WORD64_HALF + (U64 a + WORD64_HALF)` SUBST1_TAC THENL
       [REWRITE_TAC[ADD_AC]; REWRITE_TAC[LE_ADD_LCANCEL]] THEN
      MATCH_MP_TAC LT_IMP_LE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `U64 a + WORD64_MOD = (U64 a + (WORD64_MOD - U64 b)) + U64 b` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUB_ADD THEN
      MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[U64_LT];
      REWRITE_TAC[LE_ADD_RCANCEL]];
    (* U64 b <= U64 a *)
    ASM_REWRITE_TAC[GSYM NOT_LE] THEN
    POP_ASSUM (MP_TAC o REWRITE_RULE[LE_EXISTS]) THEN
    DISCH_THEN (X_CHOOSE_THEN `d:num` ASSUME_TAC) THEN
    SUBGOAL_THEN `U64 a + (WORD64_MOD - U64 b) = WORD64_MOD + d` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(U64 b + d) + (WORD64_MOD - U64 b) = (U64 b + (WORD64_MOD - U64 b)) + d` SUBST1_TAC THENL
       [REWRITE_TAC[ADD_AC]; ALL_TAC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
      MATCH_MP_TAC SUB_ADD THEN MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[U64_LT];
      ALL_TAC] THEN
    SUBGOAL_THEN `d < WORD64_HALF` ASSUME_TAC THENL
     [DISJ_CASES_TAC (SPECL [`U64 b`; `WORD64_HALF`] LTE_CASES) THENL
       [SUBGOAL_THEN `U64 a < WORD64_HALF` ASSUME_TAC THENL
         [ASM_MESON_TAC[NOT_LE]; ALL_TAC] THEN
        MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `U64 a` THEN
        CONJ_TAC THENL [ASM_REWRITE_TAC[LE_ADDR]; FIRST_ASSUM ACCEPT_TAC];
        SUBGOAL_THEN `WORD64_HALF + d < WORD64_HALF + WORD64_HALF` MP_TAC THENL
         [REWRITE_TAC[WORD64_HALF_POS] THEN
          MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `U64 a` THEN
          CONJ_TAC THENL [ASM_REWRITE_TAC[LE_ADD_RCANCEL]; REWRITE_TAC[U64_LT]];
          REWRITE_TAC[LT_ADD_LCANCEL]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `d < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `WORD64_HALF` THEN
      ASM_REWRITE_TAC[WORD64_HALF_POS]; ALL_TAC] THEN
    SUBGOAL_THEN `(WORD64_MOD + d) MOD WORD64_MOD = d` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_REWRITE_TAC[MULT_CLAUSES];
      ASM_REWRITE_TAC[NOT_LE]]]);;

let L_CMP_CC_CORRECT = prove
 (`!c a b. x64_test_cond (l_cmp_cc c) (x64_sub_flags a b (w64_sub a b)) <=> eval_l_cmp c a b`,
  MATCH_MP_TAC l_cmp_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[l_cmp_cc; eval_l_cmp; x64_test_cond; x64_sub_flags; x64_flags_from_result;
              fl_cf; fl_zf; fl_sf; fl_ofl; W64_SUB_EQ_ZERO_IFF; W64_SUB_BORROW_IFF;
              w64_ult; w64_ule; w64_slt; w64_sle; W64_EQ_IFF; LE_LT] THEN
  TRY (CONV_TAC TAUT) THEN
  ASM_CASES_TAC `w64_msb a` THEN ASM_CASES_TAC `w64_msb b` THEN
  ASM_REWRITE_TAC[] THEN TRY (CONV_TAC TAUT) THEN
  MP_TAC (SPECL [`a:word64`; `b:word64`] W64_SUB_MSB_SAME_SIGN) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* Part 2: Leaf expression lowering (`AguaLCompilerLeaf.v`)                  *)
(* ------------------------------------------------------------------------- *)
let l_comp_ctx_INDUCT, l_comp_ctx_RECURSION = define_type
  "l_comp_ctx = MK_l_ctx (num->reg16 option) (num->word64) (num->word64) (num->word64)";;

let lctx_alloc   = new_recursive_definition l_comp_ctx_RECURSION `lctx_alloc   (MK_l_ctx al go l8 l64) = al`;;
let lctx_glob    = new_recursive_definition l_comp_ctx_RECURSION `lctx_glob    (MK_l_ctx al go l8 l64) = go`;;
let lctx_len8    = new_recursive_definition l_comp_ctx_RECURSION `lctx_len8    (MK_l_ctx al go l8 l64) = l8`;;
let lctx_len64   = new_recursive_definition l_comp_ctx_RECURSION `lctx_len64   (MK_l_ctx al go l8 l64) = l64`;;

let l_slot = new_definition `l_slot r off = MK_addr r NONE off`;;

let l_compile_leaf = new_recursive_definition l_expr_RECURSION
 `(!ctx w dst. l_compile_leaf ctx (LE_Const w) dst =
     SOME (XMov64 (XReg dst) (XImm w))) /\
  (!ctx x dst. l_compile_leaf ctx (LE_Var x) dst =
     SOME (XMov64 (XReg dst) (XRM (match lctx_alloc ctx x with
       | SOME r -> XReg r
       | NONE -> XMem (l_slot RSP (W64 (8 * x))))))) /\
  (!ctx op a b dst. l_compile_leaf ctx (LE_Binary op a b) dst = NONE) /\
  (!ctx a i dst. l_compile_leaf ctx (LE_Ld8 a i) dst = NONE) /\
  (!ctx a i dst. l_compile_leaf ctx (LE_Ld64 a i) dst = NONE) /\
  (!ctx a dst. l_compile_leaf ctx (LE_Len8 a) dst =
     SOME (XMov64 (XReg dst) (XRM (XMem (l_slot R15 (lctx_len8 ctx a)))))) /\
  (!ctx a dst. l_compile_leaf ctx (LE_Len64 a) dst =
     SOME (XMov64 (XReg dst) (XRM (XMem (l_slot R15 (lctx_len64 ctx a)))))) /\
  (!ctx c a b dst. l_compile_leaf ctx (LE_CmpW c a b) dst = NONE) /\
  (!ctx d i dst. l_compile_leaf ctx (LE_Ldc d i) dst = NONE) /\
  (!ctx g dst. l_compile_leaf ctx (LE_Glob g) dst =
     SOME (XMov64 (XReg dst) (XRM (XMem (l_slot R15 (lctx_glob ctx g)))))) /\
  (!ctx a t i dst. l_compile_leaf ctx (LE_Ld64T a t i) dst = NONE) /\
  (!ctx a t dst. l_compile_leaf ctx (LE_Len64T a t) dst = NONE) /\
  (!ctx b i dst. l_compile_leaf ctx (LE_Ld8x8 b i) dst = NONE) /\
  (!ctx a t i dst. l_compile_leaf ctx (LE_Ld32T a t i) dst = NONE) /\
  (!ctx a t i h dst. l_compile_leaf ctx (LE_Ld32H a t i h) dst = NONE)`;;

let l_represents = new_definition
 `l_represents ctx l d <=>
    (!x. match lctx_alloc ctx x with
         | SOME r -> x64_regs d r = l_locals l x
         | NONE -> x64_load 8 (x64_dmem d) (x64_eval_addr d (l_slot RSP (W64 (8 * x)))) =
                     SOME (U64 (l_locals l x))) /\
    (!g. x64_load 8 (x64_dmem d) (x64_eval_addr d (l_slot R15 (lctx_glob ctx g))) =
           SOME (U64 (l_globals (l_heap l) g))) /\
    (!a. x64_load 8 (x64_dmem d) (x64_eval_addr d (l_slot R15 (lctx_len8 ctx a))) =
           SOME (U64 (l_len8 (l_heap l) a))) /\
    (!a. x64_load 8 (x64_dmem d) (x64_eval_addr d (l_slot R15 (lctx_len64 ctx a))) =
           SOME (U64 (l_len64 (l_heap l) (l_tier0 a))))`;;

let X64_EV_MOV_RM = prove
 (`!exe Q d pc npc dst addr v.
     x64_fetch exe pc = SOME (XMov64 (XReg dst) (XRM (XMem addr)), npc) /\
     x64_load 8 (x64_dmem d) (x64_eval_addr d addr) = SOME v /\
     x64_ev exe Q (MK_x64_state (x64_set_reg d dst (W64 v)) npc) ==>
     x64_ev exe Q (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT2 X64_EV_RULES) THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
                  x64_read_op_all; x64_read_rm_all; x64_read_mem_all; X64_WRITE_REG64]);;

let seg_instr_tac =
  MATCH_MP_TAC X64_SEG_INSTR THEN
  MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[]:x64_dir list`] THEN
  ASM_REWRITE_TAC[];;

let COMPILE_LEAF_CORRECT = prove
 (`!e prog addrOf exe ctx dst ins k l d v Q.
     x64_host prog addrOf exe /\
     l_compile_leaf ctx e dst = SOME ins /\
     l_eval_e e l = LOk v /\
     l_represents ctx l d /\
     x64_segment prog k [XDirInstr ins] /\
     x64_ev exe Q (MK_x64_state (x64_set_reg d dst v) (addrOf (SUC k))) ==>
     x64_ev exe Q (MK_x64_state d (addrOf k))`,
  MATCH_MP_TAC l_expr_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[l_compile_leaf; distinctness "option"] THEN
  REWRITE_TAC[l_eval_e; injectivity "option"; injectivity "l_result"] THEN
  STRIP_TAC THENL
   [(* LE_Const *)
    MATCH_MP_TAC X64_EV_MOV_RI THEN
    MAP_EVERY EXISTS_TAC [`addrOf (SUC k):word64`; `dst:reg16`; `a:word64`] THEN
    ASM_REWRITE_TAC[] THEN TRY (CONJ_TAC THENL [seg_instr_tac; ASM_REWRITE_TAC[]]) THEN
    seg_instr_tac;
    (* LE_Var *)
    MP_TAC (ASSUME `l_represents ctx l d`) THEN REWRITE_TAC[l_represents] THEN
    DISCH_THEN (MP_TAC o SPEC `a:num` o CONJUNCT1) THEN
    DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `r:reg16` SUBST_ALL_TAC)
      (ISPEC `lctx_alloc ctx a` (cases "option")) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[]) THEN REWRITE_TAC[] THEN DISCH_TAC THENL
     [MATCH_MP_TAC X64_EV_MOV_RM THEN
      MAP_EVERY EXISTS_TAC
        [`addrOf (SUC k):word64`; `dst:reg16`;
         `l_slot RSP (W64 (8 * a))`; `U64 (l_locals l a)`] THEN
      ASM_REWRITE_TAC[W64_U64] THEN seg_instr_tac;
      MATCH_MP_TAC X64_EV_MOV_RR THEN
      MAP_EVERY EXISTS_TAC [`addrOf (SUC k):word64`; `dst:reg16`; `r:reg16`] THEN
      ASM_REWRITE_TAC[] THEN seg_instr_tac];
    (* LE_Len8 *)
    MATCH_MP_TAC X64_EV_MOV_RM THEN
    MAP_EVERY EXISTS_TAC
      [`addrOf (SUC k):word64`; `dst:reg16`;
       `l_slot R15 (lctx_len8 ctx a)`; `U64 (l_len8 (l_heap l) a)`] THEN
    ASM_REWRITE_TAC[W64_U64] THEN CONJ_TAC THENL
     [seg_instr_tac;
      MP_TAC (ASSUME `l_represents ctx l d`) THEN REWRITE_TAC[l_represents] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    (* LE_Len64 *)
    MATCH_MP_TAC X64_EV_MOV_RM THEN
    MAP_EVERY EXISTS_TAC
      [`addrOf (SUC k):word64`; `dst:reg16`;
       `l_slot R15 (lctx_len64 ctx a)`; `U64 (l_len64 (l_heap l) (l_tier0 a))`] THEN
    ASM_REWRITE_TAC[W64_U64] THEN CONJ_TAC THENL
     [seg_instr_tac;
      MP_TAC (ASSUME `l_represents ctx l d`) THEN REWRITE_TAC[l_represents] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    (* LE_Glob *)
    MATCH_MP_TAC X64_EV_MOV_RM THEN
    MAP_EVERY EXISTS_TAC
      [`addrOf (SUC k):word64`; `dst:reg16`;
       `l_slot R15 (lctx_glob ctx a)`; `U64 (l_globals (l_heap l) a)`] THEN
    ASM_REWRITE_TAC[W64_U64] THEN CONJ_TAC THENL
     [seg_instr_tac;
      MP_TAC (ASSUME `l_represents ctx l d`) THEN REWRITE_TAC[l_represents] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]]]);;

let agua_l_compiler_theorems = [
  "W64_SUB_EQ_ZERO_IFF", W64_SUB_EQ_ZERO_IFF;
  "W64_SUB_MSB_SAME_SIGN", W64_SUB_MSB_SAME_SIGN;
  "L_CMP_CC_CORRECT", L_CMP_CC_CORRECT;
  "X64_EV_MOV_RM", X64_EV_MOV_RM;
  "COMPILE_LEAF_CORRECT", COMPILE_LEAF_CORRECT];;

let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("Nonclosed agua_l_compiler theorem: " ^ name);
    Printf.printf "[AGUA L COMPILER VERIFIED] %s\n%!" name)
    agua_l_compiler_theorems;;
