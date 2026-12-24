(* ========================================================================= *)
(* agua_l_statement_post.ml: Faithful HOL Light port of:                     *)
(*   1. `AguaLCompilerFuel.v`: actual `burnFuel` 2-instruction sequence      *)
(*      (`SUB R14, 1; JB ca_exhausted`), `x64_burned`, exact carry test      *)
(*      (`X64_BURNED_EMPTY_CARRY`), non-underflowing positive decrement      *)
(*      (`X64_BURNED_POSITIVE_VALUE`), register/memory preservation          *)
(*      (`X64_BURNED_FRAME`, `X64_BURNED_MEMORY`), and full operational      *)
(*      Hoare rule (`X64_EV_SUB_RI`, `X64_BURN_FUEL_CORRECT`).               *)
(*   2. `AguaLStableBases.v` & `AguaLLoopRegisters.v`: `x64_stable_bases`,   *)
(*      `x64_loop_frame`, reflexivity/transitivity, and `X64_BURNED_LOOP_FRAME`. *)
(*   3. `AguaLProtectedMemory.v`: `pl_writable`, `pl_writable_addr`,         *)
(*      `pl_pres` (ownership growth + preservation outside writable stack    *)
(*      prefix, arrays, result area, and globals), `PL_PRES_REFL`,           *)
(*      `PL_PRES_TRANS`, `PL_PRES_MONO`, `PL_PRES_OUTSIDE`,                  *)
(*      `PL_PRES_OF_FRAME`, `PL_PRES_UNCHANGED`, `PL_WRITABLE_MONO`.         *)
(*   4. `AguaLStatementPost.v`: `pl_frame_top`, `pl_spost`, `pl_gpost`,      *)
(*      `pl_tpost`, full composition algebra (`PL_SPOST_REFL`,               *)
(*      `PL_SPOST_TOP`, `PL_SPOST_TRANS`, `PL_SPOST_GPOST`, `PL_GPOST_REFL`, *)
(*      `PL_GPOST_TRANS`, `PL_GPOST_MONO`, `PL_SPOST_TRANS_G`,               *)
(*      `PL_SPOST_TRANS_T`, `PL_LOOP_FRAME_SPOST`, `PL_BURNED_SPOST`).       *)
(*   5. `X64ReplyAgreement.v`: `agua_program_results`, `agua_program_outcome`,*)
(*      `agua_shared_result`, `AGUA_COMPARE_RESULTS`, `agua_returned`,       *)
(*      `agua_reply_agreement`, and `AGUA_REPLY_AGREEMENT` (two observed     *)
(*      checker returns from arbitrary step counts and flag streams always   *)
(*      agree on PC, all 7 callee-saved registers + RSP, and active outcome).*)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats, zero MESON.                                          *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open Agua_l_syntax;;
open Agua_driver_outcome;;
open X64_while_hoare;;
open X64_memory_frames;;
open X64_call_hoare;;
open Agua_l_abi_layout;;

(* ------------------------------------------------------------------------- *)
(* Part 1: `AguaLCompilerFuel.v` — Actual `burnFuel` Operational Semantics   *)
(* ------------------------------------------------------------------------- *)
let LBL_CA_EXHAUSTED = new_definition
 `LBL_CA_EXHAUSTED = [99; 97; 95; 101; 120; 104; 97; 117; 115; 116; 101; 100]`;;

let x64_burn_fuel = new_definition
 `x64_burn_fuel =
    [XDirInstr (XBin XSub (XReg R14) (XImm (W64 1)));
     XDirInstr (XJumpIf CB LBL_CA_EXHAUSTED)]`;;

let x64_burned = new_definition
 `x64_burned (d:x64_data) =
    let old = x64_regs d R14 in
    let v = w64_sub old (W64 1) in
    x64_set_reg (x64_set_flags d (x64_sub_flags old (W64 1) v)) R14 v`;;

let X64_BURNED_EMPTY_CARRY = prove
 (`!d. x64_test_cond CB (x64_stat (x64_burned d)) <=> U64 (x64_regs d R14) = 0`,
  GEN_TAC THEN
  REWRITE_TAC[x64_burned; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[x64_test_cond; x64_set_reg; x64_set_flags; x64_stat;
              x64_sub_flags; x64_flags_from_result; fl_cf; W64_SUB_BORROW_IFF] THEN
  SUBGOAL_THEN `U64 (W64 1) = 1` SUBST1_TAC THENL
   [REWRITE_TAC[U64_W64; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `1 = SUC 0` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[LT; NOT_LT]);;

let X64_BURNED_POSITIVE_VALUE = prove
 (`!d. 0 < U64 (x64_regs d R14) ==>
       U64 (x64_regs (x64_burned d) R14) = U64 (x64_regs d R14) - 1`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[x64_burned; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg] THEN
  SUBGOAL_THEN `U64 (W64 1) = 1` ASSUME_TAC THENL
   [REWRITE_TAC[U64_W64; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `~(U64 (x64_regs d R14) < U64 (W64 1))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NOT_LT] THEN
    SUBGOAL_THEN `1 = SUC 0` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_REWRITE_TAC[LE_SUC_LT]; ALL_TAC] THEN
  MP_TAC (SPECL [`x64_regs d R14`; `W64 1`] W64_SUB_BORROW_IFF) THEN
  ASM_REWRITE_TAC[]);;

let X64_BURNED_FRAME = prove
 (`!d r. ~(r = R14) ==> x64_regs (x64_burned d) r = x64_regs d r`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[x64_burned; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg]);;

let X64_BURNED_MEMORY = prove
 (`!d. x64_dmem (x64_burned d) = x64_dmem d`,
  GEN_TAC THEN REWRITE_TAC[x64_burned; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[x64_set_reg; x64_set_flags; x64_dmem]);;

let X64_EV_SUB_RI = prove
 (`!exe Q d r imm pc npc.
     x64_fetch exe pc = SOME (XBin XSub (XReg r) (XImm imm), npc) /\
     x64_ev exe Q
       (MK_x64_state
          (let old = x64_regs d r in
           let v = w64_sub old imm in
           x64_set_reg (x64_set_flags d (x64_sub_flags old imm v)) r v)
          npc) ==>
     x64_ev exe Q (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT2 X64_EV_RULES) THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
                  x64_read_op_all; X64_READ_REG64; X64_WRITE_REG64;
                  LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[X64_READ_REG64; X64_WRITE_REG64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[X64_WRITE_REG64] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN DISCH_THEN ACCEPT_TAC);;

let X64_BURN_FUEL_CORRECT = prove
 (`!prog addrOf exe k d Q.
     x64_host prog addrOf exe /\ x64_segment prog k x64_burn_fuel /\
     x64_ev exe Q
       (MK_x64_state (x64_burned d)
          (if U64 (x64_regs d R14) = 0 then x64_labels exe LBL_CA_EXHAUSTED
           else addrOf (SUC (SUC k)))) ==>
     x64_ev exe Q (MK_x64_state d (addrOf k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x64_fetch exe (addrOf k) =
                  SOME (XBin XSub (XReg R14) (XImm (W64 1)), addrOf (SUC k))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[XDirInstr (XJumpIf CB LBL_CA_EXHAUSTED)]`] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `x64_segment prog k x64_burn_fuel` THEN REWRITE_TAC[x64_burn_fuel] THEN
      DISCH_THEN ACCEPT_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `x64_fetch exe (addrOf (SUC k)) =
                  SOME (XJumpIf CB LBL_CA_EXHAUSTED, addrOf (SUC (SUC k)))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[]:x64_dir list`] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC X64_SEG_TAIL THEN
      EXISTS_TAC `XDirInstr (XBin XSub (XReg R14) (XImm (W64 1)))` THEN
      UNDISCH_TAC `x64_segment prog k x64_burn_fuel` THEN REWRITE_TAC[x64_burn_fuel] THEN
      DISCH_THEN ACCEPT_TAC]; ALL_TAC] THEN
  MATCH_MP_TAC X64_EV_SUB_RI THEN
  MAP_EVERY EXISTS_TAC [`R14`; `W64 1`; `(addrOf:num->word64) (SUC k)`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(let old = x64_regs d R14 in
                 let v = w64_sub old (W64 1) in
                 x64_set_reg (x64_set_flags d (x64_sub_flags old (W64 1) v)) R14 v) =
                x64_burned d` SUBST1_TAC THENL
   [REWRITE_TAC[x64_burned]; ALL_TAC] THEN
  MATCH_MP_TAC X64_EV_BRANCH THEN
  MAP_EVERY EXISTS_TAC [`(addrOf:num->word64) (SUC (SUC k))`; `CB`; `LBL_CA_EXHAUSTED`] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[X64_BURNED_EMPTY_CARRY]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: `AguaLStableBases.v` & `AguaLLoopRegisters.v`                     *)
(* ------------------------------------------------------------------------- *)
let x64_stable_bases = new_definition
 `x64_stable_bases (d:x64_data) (u:x64_data) <=>
    x64_regs u RSP = x64_regs d RSP /\ x64_regs u R15 = x64_regs d R15`;;

let x64_loop_frame = new_definition
 `x64_loop_frame (d:x64_data) (u:x64_data) <=>
    x64_stable_bases d u /\
    x64_regs u RBP = x64_regs d RBP /\
    U64 (x64_regs u R14) <= U64 (x64_regs d R14)`;;

let X64_LOOP_FRAME_REFL = prove
 (`!d. x64_loop_frame d d`,
  REWRITE_TAC[x64_loop_frame; x64_stable_bases; LE_REFL]);;

let X64_LOOP_FRAME_TRANS = prove
 (`!d u v. x64_loop_frame d u /\ x64_loop_frame u v ==> x64_loop_frame d v`,
  REWRITE_TAC[x64_loop_frame; x64_stable_bases] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `U64 (x64_regs u R14)` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_BURNED_LOOP_FRAME = prove
 (`!d. 0 < U64 (x64_regs d R14) ==> x64_loop_frame d (x64_burned d)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[x64_loop_frame; x64_stable_bases] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC X64_BURNED_FRAME THEN REWRITE_TAC[distinctness "reg16"];
    MATCH_MP_TAC X64_BURNED_FRAME THEN REWRITE_TAC[distinctness "reg16"];
    MATCH_MP_TAC X64_BURNED_FRAME THEN REWRITE_TAC[distinctness "reg16"];
    ASM_SIMP_TAC[X64_BURNED_POSITIVE_VALUE] THEN
    SUBGOAL_THEN `1 <= U64 (x64_regs d R14)` ASSUME_TAC THENL
     [SUBGOAL_THEN `1 = SUC 0` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      ASM_REWRITE_TAC[LE_SUC_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `(U64 (x64_regs d R14) - 1) + 1 = U64 (x64_regs d R14)` ASSUME_TAC THENL
     [MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `U64 (x64_regs d R14) - 1 <= (U64 (x64_regs d R14) - 1) + 1` MP_TAC THENL
     [REWRITE_TAC[LE_ADD]; ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: `AguaLProtectedMemory.v` — Physical Protected Memory `pl_pres`    *)
(* ------------------------------------------------------------------------- *)
let pl_in_result = new_definition
 `pl_in_result g x <=> pl_result_start g <= x /\ x < pl_global_start g`;;

let pl_in_global = new_definition
 `pl_in_global g x <=> pl_global_start g <= x /\ x < pl_global_start g + 8 * dt_ng (pl_table g)`;;

let pl_writable = new_definition
 `pl_writable g top x <=>
    (pl_stack_low g <= x /\ x < top) \/
    pl_in_arrays g x \/
    pl_in_result g x \/
    pl_in_global g x`;;

let pl_writable_addr = new_definition
 `pl_writable_addr g top (q:word64) <=> pl_writable g top (U64 q)`;;

let pl_pres = new_definition
 `pl_pres g top (m:word64->byte8 option) (m':word64->byte8 option) <=>
    x64_preserves_ownership m m' /\
    (!x. x < WORD64_MOD /\
         ~(pl_stack_low g <= x /\ x < top) /\
         ~(pl_in_arrays g x) /\
         ~(pl_in_result g x) /\
         ~(pl_in_global g x) ==>
         m' (W64 x) = m (W64 x))`;;

let PL_PRES_REFL = prove
 (`!g top m. pl_pres g top m m`,
  REWRITE_TAC[pl_pres; X64_OWNERSHIP_REFL]);;

let PL_PRES_TRANS = prove
 (`!g top m m' m''.
     pl_pres g top m m' /\ pl_pres g top m' m'' ==>
     pl_pres g top m m''`,
  REWRITE_TAC[pl_pres] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC X64_OWNERSHIP_TRANS THEN EXISTS_TAC `m':word64->byte8 option` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    TRANS_TAC EQ_TRANS `(m':word64->byte8 option) (W64 x)` THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let PL_PRES_MONO = prove
 (`!g top top' m m'.
     pl_pres g top m m' /\ top <= top' ==>
     pl_pres g top' m m'`,
  REWRITE_TAC[pl_pres] THEN REPEAT STRIP_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    STRIP_TAC THEN UNDISCH_TAC `~(pl_stack_low g <= x /\ x < top')` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `top:num` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

let PL_PRES_OUTSIDE = prove
 (`!g top m m' q.
     pl_pres g top m m' /\ ~(pl_writable_addr g top q) ==>
     m' q = m q`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[pl_pres; pl_writable_addr; pl_writable;
              TAUT `~(a \/ b) <=> ~a /\ ~b`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `W64 (U64 q) = q` (fun h -> ONCE_REWRITE_TAC[GSYM h]) THENL
   [MATCH_ACCEPT_TAC W64_U64; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_ACCEPT_TAC U64_LT);;

let PL_PRES_OF_FRAME = prove
 (`!g top A B d u.
     x64_preserves_ownership (x64_dmem d) (x64_dmem u) /\
     x64_full_frame A B d u /\
     (!q. B q ==> pl_writable_addr g top q) ==>
     pl_pres g top (x64_dmem d) (x64_dmem u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pl_pres; x64_full_frame; pl_writable_addr; pl_writable] THEN
  REPEAT STRIP_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(pl_stack_low g <= U64 (W64 x) /\ U64 (W64 x) < top) \/
                  pl_in_arrays g (U64 (W64 x)) \/
                  pl_in_result g (U64 (W64 x)) \/
                  pl_in_global g (U64 (W64 x))` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `U64 (W64 x) = x` SUBST1_TAC THENL
     [REWRITE_TAC[U64_W64] THEN MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]]]);;

let PL_PRES_UNCHANGED = prove
 (`!g top m m'. m' = m ==> pl_pres g top m m'`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[PL_PRES_REFL]);;

let PL_WRITABLE_MONO = prove
 (`!g top top' q.
     top <= top' /\ pl_writable_addr g top q ==>
     pl_writable_addr g top' q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pl_writable_addr; pl_writable] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 STRIP_ASSUME_TAC ASSUME_TAC)) THENL
   [DISJ1_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `top:num` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: `AguaLStatementPost.v` — SPost / GPost / TPost Algebra            *)
(* ------------------------------------------------------------------------- *)
let pl_frame_top = new_definition
 `pl_frame_top (d:x64_data) (f:num) = U64 (x64_regs d RSP) + 8 * f`;;

let pl_spost = new_definition
 `pl_spost g f (d:x64_data) (u:x64_data) <=>
    x64_regs u RSP = x64_regs d RSP /\
    x64_regs u RBP = x64_regs d RBP /\
    x64_regs u R15 = x64_regs d R15 /\
    U64 (x64_regs u R14) <= U64 (x64_regs d R14) /\
    pl_pres g (pl_frame_top d f) (x64_dmem d) (x64_dmem u)`;;

let pl_gpost = new_definition
 `pl_gpost g top (d:x64_data) (u:x64_data) <=>
    x64_regs u RBP = x64_regs d RBP /\
    pl_pres g top (x64_dmem d) (x64_dmem u)`;;

let pl_tpost = new_definition
 `pl_tpost g f (d:x64_data) (u:x64_data) <=>
    U64 (x64_regs u RSP) = pl_frame_top d f + 8 /\
    x64_regs u RBP = x64_regs d RBP /\
    x64_regs u R15 = x64_regs d R15 /\
    U64 (x64_regs u R14) <= U64 (x64_regs d R14) /\
    pl_pres g (pl_frame_top d f) (x64_dmem d) (x64_dmem u)`;;

let PL_SPOST_REFL = prove
 (`!g f d. pl_spost g f d d`,
  REWRITE_TAC[pl_spost; LE_REFL; PL_PRES_REFL]);;

let PL_SPOST_TOP = prove
 (`!g f d u. pl_spost g f d u ==> pl_frame_top u f = pl_frame_top d f`,
  REWRITE_TAC[pl_spost; pl_frame_top] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let PL_SPOST_TRANS = prove
 (`!g f d u v. pl_spost g f d u /\ pl_spost g f u v ==> pl_spost g f d v`,
  REWRITE_TAC[pl_spost; pl_frame_top] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `U64 (x64_regs u R14)` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC PL_PRES_TRANS THEN EXISTS_TAC `x64_dmem u` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `pl_pres g (U64 (x64_regs u RSP) + 8 * f) (x64_dmem u) (x64_dmem v)` THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]]);;

let PL_SPOST_GPOST = prove
 (`!g f d u. pl_spost g f d u ==> pl_gpost g (pl_frame_top d f) d u`,
  REWRITE_TAC[pl_spost; pl_gpost] THEN REPEAT STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let PL_GPOST_REFL = prove
 (`!g top d. pl_gpost g top d d`,
  REWRITE_TAC[pl_gpost; PL_PRES_REFL]);;

let PL_GPOST_TRANS = prove
 (`!g top d u v. pl_gpost g top d u /\ pl_gpost g top u v ==> pl_gpost g top d v`,
  REWRITE_TAC[pl_gpost] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC PL_PRES_TRANS THEN EXISTS_TAC `x64_dmem u` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let PL_GPOST_MONO = prove
 (`!g top top' d u. pl_gpost g top d u /\ top <= top' ==> pl_gpost g top' d u`,
  REWRITE_TAC[pl_gpost] THEN REPEAT STRIP_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC PL_PRES_MONO THEN EXISTS_TAC `top:num` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let PL_SPOST_TRANS_G = prove
 (`!g f d u v.
     pl_spost g f d u /\ pl_gpost g (pl_frame_top u f) u v ==>
     pl_gpost g (pl_frame_top d f) d v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `pl_frame_top u f = pl_frame_top d f` ASSUME_TAC THENL
   [MATCH_MP_TAC PL_SPOST_TOP THEN EXISTS_TAC `g:phys_layout` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC PL_GPOST_TRANS THEN EXISTS_TAC `u:x64_data` THEN CONJ_TAC THENL
   [MATCH_MP_TAC PL_SPOST_GPOST THEN FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `pl_gpost g (pl_frame_top u f) u v` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]);;

let PL_SPOST_TRANS_T = prove
 (`!g f d u v. pl_spost g f d u /\ pl_tpost g f u v ==> pl_tpost g f d v`,
  REWRITE_TAC[pl_spost; pl_tpost; pl_frame_top] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `U64 (x64_regs u R14)` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC PL_PRES_TRANS THEN EXISTS_TAC `x64_dmem u` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `pl_pres g (U64 (x64_regs u RSP) + 8 * f) (x64_dmem u) (x64_dmem v)` THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]]);;

let PL_LOOP_FRAME_SPOST = prove
 (`!g f d u.
     x64_loop_frame d u /\ pl_pres g (pl_frame_top d f) (x64_dmem d) (x64_dmem u) ==>
     pl_spost g f d u`,
  REWRITE_TAC[x64_loop_frame; x64_stable_bases; pl_spost] THEN
  REPEAT STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let PL_BURNED_SPOST = prove
 (`!g f d. 0 < U64 (x64_regs d R14) ==> pl_spost g f d (x64_burned d)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PL_LOOP_FRAME_SPOST THEN CONJ_TAC THENL
   [MATCH_MP_TAC X64_BURNED_LOOP_FRAME THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[X64_BURNED_MEMORY; PL_PRES_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: `X64ReplyAgreement.v` — Multi-Trace Checker Return Agreement      *)
(* ------------------------------------------------------------------------- *)
let agua_program_outcome = new_definition
 `agua_program_outcome
    (prog_res:(word64 list)->x64_data->bool)
    (mem_rel:l_mem->(word64->byte8 option)->bool)
    (r:((word64 list)#l_mem) l_result) (u:x64_data) <=>
    x64_regs u RDX = W64 1 \/
    match r with
    | LOk p ->
        x64_regs u RDX = W64 0 /\
        prog_res (FST p) u /\
        mem_rel (SND p) (x64_dmem u)
    | LError e ->
        ~(e = LErr_OutOfFuel) /\
        x64_regs u RDX = W64 2 /\
        x64_regs u RAX = l_error_code e`;;

let agua_shared_result = new_definition
 `agua_shared_result
    (prog_res:(word64 list)->x64_data->bool)
    (mem_rel:l_mem->(word64->byte8 option)->bool)
    (r:((word64 list)#l_mem) l_result) (u:x64_data) (v:x64_data) <=>
    x64_regs u RDX = W64 1 \/ x64_regs v RDX = W64 1 \/
    (x64_regs u RDX = x64_regs v RDX /\ x64_regs u RAX = x64_regs v RAX /\
     ((?vs m. r = LOk (vs, m) /\
        x64_regs u RDX = W64 0 /\ x64_regs v RDX = W64 0 /\
        x64_regs u RAX = l_hd0 vs /\ x64_regs v RAX = l_hd0 vs /\
        prog_res vs u /\ prog_res vs v /\
        mem_rel m (x64_dmem u) /\ mem_rel m (x64_dmem v)) \/
      (?e. r = LError e /\ ~(e = LErr_OutOfFuel) /\
        x64_regs u RDX = W64 2 /\ x64_regs v RDX = W64 2 /\
        x64_regs u RAX = l_error_code e /\ x64_regs v RAX = l_error_code e)))`;;

let AGUA_COMPARE_RESULTS = prove
 (`!prog_res mem_rel r u v.
     (!vs x. prog_res vs x ==> x64_regs x RAX = l_hd0 vs) /\
     agua_program_outcome prog_res mem_rel r u /\
     agua_program_outcome prog_res mem_rel r v ==>
     agua_shared_result prog_res mem_rel r u v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[agua_program_outcome; agua_shared_result] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC)
      (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC))) THENL
   [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISJ2_TAC THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISJ2_TAC THEN DISJ2_TAC THEN
    DISJ_CASES_THEN2 (X_CHOOSE_THEN `p:(word64 list)#l_mem` ASSUME_TAC)
                     (X_CHOOSE_THEN `e:l_error` ASSUME_TAC)
      (ISPEC `r:((word64 list)#l_mem) l_result` (cases "l_result")) THENL
     [(* LOk p *)
      POP_ASSUM (fun hr ->
        POP_ASSUM (fun hv ->
          POP_ASSUM (fun hu ->
            MP_TAC hu THEN MP_TAC hv THEN REWRITE_TAC[hr] THEN ASSUME_TAC hr))) THEN
      DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
      SUBGOAL_THEN `x64_regs u RAX = l_hd0 (FST (p:(word64 list)#l_mem))` ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `x64_regs v RAX = l_hd0 (FST (p:(word64 list)#l_mem))` ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
      MAP_EVERY EXISTS_TAC [`FST (p:(word64 list)#l_mem)`; `SND (p:(word64 list)#l_mem)`] THEN
      ASM_REWRITE_TAC[PAIR];
      (* LError e *)
      POP_ASSUM (fun hr ->
        POP_ASSUM (fun hv ->
          POP_ASSUM (fun hu ->
            MP_TAC hu THEN MP_TAC hv THEN REWRITE_TAC[hr] THEN ASSUME_TAC hr))) THEN
      DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
      ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN EXISTS_TAC `e:l_error` THEN
      ASM_REWRITE_TAC[]]]);;

let agua_checker_return_obs = new_definition
 `agua_checker_return_obs
    (prog_res:(word64 list)->x64_data->bool)
    (mem_rel:l_mem->(word64->byte8 option)->bool)
    (sp:num) (orig:x64_data) (target:word64)
    (r:((word64 list)#l_mem) l_result) (s:x64_state) <=>
    x64_pc s = target /\
    x64_regs (x64_machine s) RSP = W64 (sp + 8) /\
    x64_regs (x64_machine s) RBP = x64_regs orig RBP /\
    x64_regs (x64_machine s) RBX = x64_regs orig RBX /\
    x64_regs (x64_machine s) R12 = x64_regs orig R12 /\
    x64_regs (x64_machine s) R13 = x64_regs orig R13 /\
    x64_regs (x64_machine s) R14 = x64_regs orig R14 /\
    x64_regs (x64_machine s) R15 = x64_regs orig R15 /\
    agua_program_outcome prog_res mem_rel r (x64_machine s)`;;

let agua_reply_agreement = new_definition
 `agua_reply_agreement
    (prog_res:(word64 list)->x64_data->bool)
    (mem_rel:l_mem->(word64->byte8 option)->bool)
    (r:((word64 list)#l_mem) l_result) (s:x64_state) (t:x64_state) <=>
    x64_pc s = x64_pc t /\
    x64_regs (x64_machine s) RSP = x64_regs (x64_machine t) RSP /\
    x64_regs (x64_machine s) RBP = x64_regs (x64_machine t) RBP /\
    x64_regs (x64_machine s) RBX = x64_regs (x64_machine t) RBX /\
    x64_regs (x64_machine s) R12 = x64_regs (x64_machine t) R12 /\
    x64_regs (x64_machine s) R13 = x64_regs (x64_machine t) R13 /\
    x64_regs (x64_machine s) R14 = x64_regs (x64_machine t) R14 /\
    x64_regs (x64_machine s) R15 = x64_regs (x64_machine t) R15 /\
    agua_shared_result prog_res mem_rel r (x64_machine s) (x64_machine t)`;;

let AGUA_REPLY_AGREEMENT = prove
 (`!prog_res mem_rel sp orig target r s t.
     (!vs x. prog_res vs x ==> x64_regs x RAX = l_hd0 vs) /\
     agua_checker_return_obs prog_res mem_rel sp orig target r s /\
     agua_checker_return_obs prog_res mem_rel sp orig target r t ==>
     agua_reply_agreement prog_res mem_rel r s t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[agua_checker_return_obs; agua_reply_agreement] THEN
  REPEAT STRIP_TAC THEN TRY (ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC AGUA_COMPARE_RESULTS THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let agua_l_statement_post_theorems =
 [ "X64_BURNED_EMPTY_CARRY", X64_BURNED_EMPTY_CARRY;
   "X64_BURNED_POSITIVE_VALUE", X64_BURNED_POSITIVE_VALUE;
   "X64_BURNED_FRAME", X64_BURNED_FRAME;
   "X64_BURNED_MEMORY", X64_BURNED_MEMORY;
   "X64_EV_SUB_RI", X64_EV_SUB_RI;
   "X64_BURN_FUEL_CORRECT", X64_BURN_FUEL_CORRECT;
   "X64_LOOP_FRAME_REFL", X64_LOOP_FRAME_REFL;
   "X64_LOOP_FRAME_TRANS", X64_LOOP_FRAME_TRANS;
   "X64_BURNED_LOOP_FRAME", X64_BURNED_LOOP_FRAME;
   "PL_PRES_REFL", PL_PRES_REFL;
   "PL_PRES_TRANS", PL_PRES_TRANS;
   "PL_PRES_MONO", PL_PRES_MONO;
   "PL_PRES_OUTSIDE", PL_PRES_OUTSIDE;
   "PL_PRES_OF_FRAME", PL_PRES_OF_FRAME;
   "PL_PRES_UNCHANGED", PL_PRES_UNCHANGED;
   "PL_WRITABLE_MONO", PL_WRITABLE_MONO;
   "PL_SPOST_REFL", PL_SPOST_REFL;
   "PL_SPOST_TOP", PL_SPOST_TOP;
   "PL_SPOST_TRANS", PL_SPOST_TRANS;
   "PL_SPOST_GPOST", PL_SPOST_GPOST;
   "PL_GPOST_REFL", PL_GPOST_REFL;
   "PL_GPOST_TRANS", PL_GPOST_TRANS;
   "PL_GPOST_MONO", PL_GPOST_MONO;
   "PL_SPOST_TRANS_G", PL_SPOST_TRANS_G;
   "PL_SPOST_TRANS_T", PL_SPOST_TRANS_T;
   "PL_LOOP_FRAME_SPOST", PL_LOOP_FRAME_SPOST;
   "PL_BURNED_SPOST", PL_BURNED_SPOST;
   "AGUA_COMPARE_RESULTS", AGUA_COMPARE_RESULTS;
   "AGUA_REPLY_AGREEMENT", AGUA_REPLY_AGREEMENT ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed Agua L statement post theorem: " ^ name);
      Printf.printf "[AGUA L STATEMENT POST VERIFIED] %s\n%!" name)
    agua_l_statement_post_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in agua_l_statement_post";;
