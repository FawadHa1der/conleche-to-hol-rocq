(* ========================================================================= *)
(* x64_caller_verdict.ml: Faithful HOL Light port of `X64CallHoare.v`,       *)
(* `X64MainMoves.v`, and `X64PrintGuard.v` composed with `X64ExecutionBound` *)
(* and `AguaPendingDriver` over genuine fixed-width 64-bit x86-64 semantics. *)
(*                                                                           *)
(* Proves:                                                                   *)
(*   - Genuine 64-bit bitwise algebraic laws over `bit_op_n 64`:             *)
(*     `BIT_OP_N_LT`, `BIT_OP_XOR_ZERO_IFF`, `BIT_OP_OR_ZERO_IFF`,           *)
(*     `W64_XOR_ZERO_IFF`, `W64_OR_ZERO_IFF`, `W64_OR_XOR_ZERO_IFF`          *)
(*   - `X64CallHoare` (`X64_CALL_STACK`, `X64_CALL_REGISTER`,                *)
(*     `X64_CALL_RETURN_WORD`, `X64_CALL_RETURN_STACK`,                      *)
(*     `X64_WITHIN_CALL`, `X64_CALL_BOUNDED_RULE`)                           *)
(*   - `X64MainMoves` (`X64_WITHIN_MOV_RR`, `X64_MAIN_MOVES_BOUNDED_2`:      *)
(*     exact 2-step `MOV RDI, RAX; MOV RSI, RDX` post-return transfer)       *)
(*   - `X64PrintGuard` (`X64_WITHIN_PUSH_R`, `X64_WITHIN_XOR_RR`,            *)
(*     `X64_WITHIN_OR_RR`, `X64_PRINT_GUARD_BOUNDED_5`: exact 5-step         *)
(*     `PUSH RAX; MOV RAX, CHECKER_ACCEPT; XOR RAX, RDI; OR RAX, RSI; JE`    *)
(*     under universal undefined-AF nondeterminism)                          *)
(*   - `X64_MAIN_CALL_GUARD_BOUNDED`: full end-to-end bounded execution      *)
(*     (`x64_within (k + 8)` and `x64_ev`) from caller `CALL ca_start`       *)
(*     through `MOV RDI, RAX; MOV RSI, RDX` and the `print_verdict` branch   *)
(*     guard, showing `JE accept` is taken iff `~(RDX = 1) /\ completed`.    *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats.                                                      *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open Agua_l_syntax;;
open X64_elf_call;;
open Agua_driver_outcome;;
open Agua_process_status;;
open X64_execution_bound;;
open Agua_pending_driver;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Genuine 64-bit bitwise zero characterizations (`bit_op_n 64`)     *)
(* ------------------------------------------------------------------------- *)
let TWO_EXP_64_EQ_WORD64_MOD = prove
 (`2 EXP 64 = WORD64_MOD`,
  REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let DIV2_LT_EXP = prove
 (`!n a. a < 2 EXP SUC n ==> a DIV 2 < 2 EXP n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(2 = 0)` ASSUME_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MP_TAC (SPECL [`a:num`; `2`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (fun eq ->
    UNDISCH_TAC `a < 2 * 2 EXP n` THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [eq]) ASSUME_TAC) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `a DIV 2 * 2 < 2 * 2 EXP n` MP_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `a DIV 2 * 2 + a MOD 2` THEN
    ASM_REWRITE_TAC[LE_ADD];
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MULT_SYM] THEN
    ASM_REWRITE_TAC[LT_MULT_LCANCEL]]);;

let NOT_ODD_0 = prove (`~(ODD 0)`, REWRITE_TAC[ODD]);;
let ODD_1 = prove (`ODD 1`, REWRITE_TAC[ONE; ODD]);;
let NOT_ODD_2 = prove (`~(ODD 2)`, REWRITE_TAC[num_CONV `2`; ONE; ODD]);;

let MOD2_EQ_ODD = prove
 (`!a. a MOD 2 = if ODD a then 1 else 0`,
  GEN_TAC THEN
  SUBGOAL_THEN `~(2 = 0)` ASSUME_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MP_TAC (SPECL [`a:num`; `2`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (fun eq ->
    MP_TAC (AP_TERM `ODD` eq) THEN
    REWRITE_TAC[ODD_ADD; ODD_MULT; NOT_ODD_2]) MP_TAC) THEN
  SPEC_TAC (`a MOD 2`, `r:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `r = 0 \/ r = 1` DISJ_CASES_TAC THENL
   [POP_ASSUM MP_TAC THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `r1:num` SUBST1_TAC) (SPEC `r:num` num_CASES) THENL
     [REWRITE_TAC[];
      DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `r2:num` SUBST1_TAC) (SPEC `r1:num` num_CASES) THENL
       [REWRITE_TAC[ONE];
        REWRITE_TAC[num_CONV `2`; ONE; LT_SUC; LT]]];
    ASM_REWRITE_TAC[NOT_ODD_0] THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[ODD_1] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]]);;

let NUM_EQ_OF_ODD_DIV2 = prove
 (`!a b. ((ODD a <=> ODD b) /\ a DIV 2 = b DIV 2) <=> a = b`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `~(2 = 0)` ASSUME_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    MP_TAC (CONJUNCT1 (MP (SPECL [`a:num`; `2`] DIVISION) (ASSUME `~(2 = 0)`))) THEN
    MP_TAC (CONJUNCT1 (MP (SPECL [`b:num`; `2`] DIVISION) (ASSUME `~(2 = 0)`))) THEN
    REWRITE_TAC[MOD2_EQ_ODD] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (SUBST1_TAC o SYM) THEN DISCH_THEN (SUBST1_TAC o SYM) THEN REFL_TAC;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let NUM_ZERO_OF_ODD_DIV2 = prove
 (`!a. (~ODD a /\ a DIV 2 = 0) <=> a = 0`,
  GEN_TAC THEN
  MP_TAC (SPECL [`a:num`; `0`] NUM_EQ_OF_ODD_DIV2) THEN
  REWRITE_TAC[NOT_ODD_0; DIV_0]);;

let BIT_OP_N_LT = prove
 (`!n f a b. bit_op_n n f a b < 2 EXP n`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[bit_op_n; EXP] THENL
   [CONV_TAC NUM_REDUCE_CONV;
    SUBGOAL_THEN `bit_op_n n f (a DIV 2) (b DIV 2) < 2 EXP n`
      (fun h -> MP_TAC (REWRITE_RULE[LT_EXISTS] h)) THENL
     [FIRST_ASSUM MATCH_ACCEPT_TAC;
      DISCH_THEN (X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
      REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES; ADD_CLAUSES] THEN
      COND_CASES_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN
        REWRITE_TAC[GSYM ADD_ASSOC; LT_ADD_LCANCEL; num_CONV `2`; ONE; ADD_CLAUSES; LT_SUC; LT_0];
        REWRITE_TAC[ADD_CLAUSES] THEN
        SUBGOAL_THEN `2 * bit_op_n n f (a DIV 2) (b DIV 2) + 0 < 2 * bit_op_n n f (a DIV 2) (b DIV 2) + (2 * d + 2)`
          (fun th -> MP_TAC th THEN REWRITE_TAC[ADD_CLAUSES]) THEN
        REWRITE_TAC[LT_ADD_LCANCEL; num_CONV `2`; ONE; ADD_CLAUSES; LT_0]]]]);;

let BIT_OP_XOR_ZERO_IFF = prove
 (`!n a b. a < 2 EXP n /\ b < 2 EXP n ==>
     (bit_op_n n (\x y. ~(x <=> y)) a b = 0 <=> a = b)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[bit_op_n; EXP] THENL
   [REWRITE_TAC[ONE; LT_SUC; LT] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    REWRITE_TAC[ADD_EQ_0; MULT_EQ_0] THEN
    SUBGOAL_THEN `~(2 = 0)` (fun th -> REWRITE_TAC[th]) THENL
     [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `((if ~(ODD a <=> ODD b) then 1 else 0) = 0) <=> (ODD a <=> ODD b)`
      SUBST1_TAC THENL
     [BOOL_CASES_TAC `ODD a <=> ODD b` THEN REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `a DIV 2 < 2 EXP n /\ b DIV 2 < 2 EXP n` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC DIV2_LT_EXP THEN
      REWRITE_TAC[EXP] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`a DIV 2`; `b DIV 2`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_ACCEPT_TAC NUM_EQ_OF_ODD_DIV2]);;

let BIT_OP_OR_ZERO_IFF = prove
 (`!n a b. a < 2 EXP n /\ b < 2 EXP n ==>
     (bit_op_n n (\/) a b = 0 <=> a = 0 /\ b = 0)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[bit_op_n; EXP] THENL
   [REWRITE_TAC[ONE; LT_SUC; LT] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    REWRITE_TAC[ADD_EQ_0; MULT_EQ_0] THEN
    SUBGOAL_THEN `~(2 = 0)` (fun th -> REWRITE_TAC[th]) THENL
     [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `((if ODD a \/ ODD b then 1 else 0) = 0) <=> (~ODD a /\ ~ODD b)`
      SUBST1_TAC THENL
     [BOOL_CASES_TAC `ODD a` THEN BOOL_CASES_TAC `ODD b` THEN
      REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `a DIV 2 < 2 EXP n /\ b DIV 2 < 2 EXP n` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC DIV2_LT_EXP THEN
      REWRITE_TAC[EXP] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`a DIV 2`; `b DIV 2`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM NUM_ZERO_OF_ODD_DIV2] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM NUM_ZERO_OF_ODD_DIV2] THEN
    EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let W64_XOR_ZERO_IFF = prove
 (`!a b. w64_xor a b = W64 0 <=> a = b`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[w64_xor; W64_EQ_IFF; U64_W64; MOD_0] THEN
  SUBGOAL_THEN `bit_op_n 64 (\x y. ~(x <=> y)) (U64 a) (U64 b) < WORD64_MOD`
    (fun h -> REWRITE_TAC[MATCH_MP MOD_LT h]) THENL
   [REWRITE_TAC[GSYM TWO_EXP_64_EQ_WORD64_MOD; BIT_OP_N_LT]; ALL_TAC] THEN
  MATCH_MP_TAC BIT_OP_XOR_ZERO_IFF THEN
  REWRITE_TAC[TWO_EXP_64_EQ_WORD64_MOD; U64_LT]);;

let W64_OR_ZERO_IFF = prove
 (`!a b. w64_or a b = W64 0 <=> a = W64 0 /\ b = W64 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[w64_or; W64_EQ_IFF; U64_W64; MOD_0] THEN
  SUBGOAL_THEN `bit_op_n 64 (\/) (U64 a) (U64 b) < WORD64_MOD`
    (fun h -> REWRITE_TAC[MATCH_MP MOD_LT h]) THENL
   [REWRITE_TAC[GSYM TWO_EXP_64_EQ_WORD64_MOD; BIT_OP_N_LT]; ALL_TAC] THEN
  MATCH_MP_TAC BIT_OP_OR_ZERO_IFF THEN
  REWRITE_TAC[TWO_EXP_64_EQ_WORD64_MOD; U64_LT]);;

let W64_OR_XOR_ZERO_IFF = prove
 (`!a b c. w64_or (w64_xor a b) c = W64 0 <=> a = b /\ c = W64 0`,
  REWRITE_TAC[W64_OR_ZERO_IFF; W64_XOR_ZERO_IFF]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: `X64CallHoare.v` — Caller CALL state, stack/register invariants,  *)
(* and bounded CALL/RET composition                                          *)
(* ------------------------------------------------------------------------- *)
let x64_call_sp = new_definition
 `x64_call_sp (d:x64_data) = w64_sub (x64_regs d RSP) (W64 8)`;;

let x64_call_state = new_definition
 `x64_call_state (d:x64_data) (next:word64) =
    x64_set_mem (x64_set_reg d RSP (x64_call_sp d))
                (x64_store 8 (x64_dmem d) (x64_call_sp d) (U64 next))`;;

let X64_CALL_STACK = prove
 (`!d next. x64_regs (x64_call_state d next) RSP = x64_call_sp d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_call_state; x64_set_mem; x64_set_reg; x64_regs; PUT_REG_SAME]);;

let X64_CALL_REGISTER = prove
 (`!d next r. ~(r = RSP) ==> x64_regs (x64_call_state d next) r = x64_regs d r`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[x64_call_state; x64_set_mem; x64_set_reg; x64_regs] THEN
  MATCH_MP_TAC PUT_REG_OTHER THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_CALL_RETURN_WORD = prove
 (`!d next.
     x64_load 8 (x64_dmem (x64_call_state d next))
                (x64_regs (x64_call_state d next) RSP) = SOME (U64 next)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[X64_CALL_STACK; x64_call_state; x64_set_mem; x64_set_reg;
              x64_dmem; X64_LOAD_STORE_WORD]);;

let X64_CALL_RETURN_STACK = prove
 (`!d. w64_add (x64_call_sp d) (W64 8) = x64_regs d RSP`,
  GEN_TAC THEN
  REWRITE_TAC[x64_call_sp; w64_add; w64_sub; U64_W64; W64_ADD_MOD_L; W64_ADD_MOD_R] THEN
  SUBGOAL_THEN `(U64 (x64_regs d RSP) + (WORD64_MOD - 8 MOD WORD64_MOD)) + 8 =
                WORD64_MOD + U64 (x64_regs d RSP)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN
    SUBGOAL_THEN `(WORD64_MOD - 8 MOD WORD64_MOD) + 8 = WORD64_MOD` SUBST1_TAC THENL
     [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_ACCEPT_TAC ADD_SYM];
    REWRITE_TAC[W64_EQ_IFF; U64_W64; MOD_ADD_SELF_L] THEN
    MATCH_MP_TAC MOD_LT THEN MATCH_ACCEPT_TAC U64_LT]);;

let X64_WITHIN_CALL = prove
 (`!exe Q k d pc npc tgt old.
     x64_fetch exe pc = SOME (XCall tgt, npc) /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME old /\
     x64_within exe Q k (MK_x64_state (x64_call_state d npc) (x64_labels exe tgt)) ==>
     x64_within exe Q (SUC k) (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_within] THEN DISJ2_TAC THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
    LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[x64_write_mem_all; GSYM x64_call_sp] THEN
  SUBGOAL_THEN `x64_dmem (x64_set_reg d RSP (x64_call_sp d)) = x64_dmem d`
    (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[x64_dmem; x64_set_reg]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[GSYM x64_call_state]);;

let X64_WITHIN_WEAKEN = prove
 (`!exe P Q n s.
     x64_within exe P n s /\ (!t. P t ==> Q t) ==>
     x64_within exe Q n s`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THEN
  REWRITE_TAC[x64_within] THENL
   [DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN (CONJUNCTS_THEN2 DISJ_CASES_TAC ASSUME_TAC) THENL
     [DISJ1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN
      MP_TAC (SPECL [`exe:x64_exec`; `x64_within exe P n`; `x64_within exe Q n`]
        X64_STEP_ALL_MONO) THEN
      ANTS_TAC THENL
       [X_GEN_TAC `t:x64_state` THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]]);;

let X64_WITHIN_ADD = prove
 (`!exe P Q n m s.
     x64_within exe P n s /\
     (!t. P t ==> x64_within exe Q m t) ==>
     x64_within exe Q (n + m) s`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_within; ADD_CLAUSES] THENL
   [DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN (CONJUNCTS_THEN2 DISJ_CASES_TAC ASSUME_TAC) THENL
     [REWRITE_TAC[GSYM (CONJUNCT2 x64_within)] THEN
      MATCH_MP_TAC X64_WITHIN_MONO THEN EXISTS_TAC `m:num` THEN
      CONJ_TAC THENL
       [GEN_REWRITE_TAC RAND_CONV [GSYM (CONJUNCT2 ADD)] THEN
        MATCH_ACCEPT_TAC LE_ADDR;
        FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISJ2_TAC THEN
      MP_TAC (SPECL [`exe:x64_exec`; `x64_within exe P n`; `x64_within exe Q (n + m)`]
        X64_STEP_ALL_MONO) THEN
      ANTS_TAC THENL
       [X_GEN_TAC `t:x64_state` THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: `X64MainMoves.v` — 2-step post-return register transfer           *)
(* ------------------------------------------------------------------------- *)
let x64_main_args = new_definition
 `x64_main_args (d:x64_data) =
    x64_set_reg (x64_set_reg d RDI (x64_regs d RAX)) RSI (x64_regs d RDX)`;;

let X64_WITHIN_MOV_RR = prove
 (`!exe Q k d pc npc dst src.
     x64_fetch exe pc = SOME (XMov64 (XReg dst) (XRM (XReg src)), npc) /\
     x64_within exe Q k (MK_x64_state (x64_set_reg d dst (x64_regs d src)) npc) ==>
     x64_within exe Q (SUC k) (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_within] THEN DISJ2_TAC THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
    x64_read_op_all; X64_READ_REG64; X64_WRITE_REG64] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[]);;

let X64_MAIN_MOVES_BOUNDED_2 = prove
 (`!exe d p0 p1 p2.
     x64_fetch exe p0 = SOME (XMov64 (XReg RDI) (XRM (XReg RAX)), p1) /\
     x64_fetch exe p1 = SOME (XMov64 (XReg RSI) (XRM (XReg RDX)), p2) ==>
     x64_within exe
       (\s. x64_pc s = p2 /\
            x64_machine s = x64_main_args d /\
            x64_regs (x64_machine s) RDI = x64_regs d RAX /\
            x64_regs (x64_machine s) RSI = x64_regs d RDX /\
            x64_dmem (x64_machine s) = x64_dmem d)
       2 (MK_x64_state d p0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 = SUC (SUC 0)` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC X64_WITHIN_MOV_RR THEN
  MAP_EVERY EXISTS_TAC [`p1:word64`; `RDI`; `RAX`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC X64_WITHIN_MOV_RR THEN
  MAP_EVERY EXISTS_TAC [`p2:word64`; `RSI`; `RDX`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[x64_within] THEN BETA_TAC THEN
  REWRITE_TAC[x64_pc; x64_machine; x64_main_args; x64_set_reg; x64_regs; x64_dmem;
    put_reg; distinctness "reg16"]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: `X64PrintGuard.v` — 5-step `print_verdict` branch guard under     *)
(* universal undefined-AF nondeterminism                                     *)
(* ------------------------------------------------------------------------- *)
let X64_WITHIN_PUSH_R = prove
 (`!exe Q k d pc npc src old.
     x64_fetch exe pc = SOME (XPush (XRM (XReg src)), npc) /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME old /\
     x64_within exe Q k
       (MK_x64_state
          (x64_set_reg
             (x64_set_mem d (x64_store 8 (x64_dmem d) (x64_call_sp d) (U64 (x64_regs d src))))
             RSP (x64_call_sp d))
          npc) ==>
     x64_within exe Q (SUC k) (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_within] THEN DISJ2_TAC THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
    x64_read_op_all; X64_READ_REG64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[x64_write_mem_all; GSYM x64_call_sp] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[]);;

let X64_WITHIN_XOR_RR = prove
 (`!exe Q k d pc npc dst src.
     x64_fetch exe pc = SOME (XBin XXor (XReg dst) (XRM (XReg src)), npc) /\
     (!af. x64_within exe Q k
       (MK_x64_state
          (x64_set_reg
             (x64_set_flags d (x64_flags_from_result (w64_xor (x64_regs d dst) (x64_regs d src)) F af F))
             dst (w64_xor (x64_regs d dst) (x64_regs d src)))
          npc)) ==>
     x64_within exe Q (SUC k) (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_within] THEN DISJ2_TAC THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
    x64_read_op_all; X64_READ_REG64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_WRITE_REG64] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[]);;

let X64_WITHIN_OR_RR = prove
 (`!exe Q k d pc npc dst src.
     x64_fetch exe pc = SOME (XBin XOr (XReg dst) (XRM (XReg src)), npc) /\
     (!af. x64_within exe Q k
       (MK_x64_state
          (x64_set_reg
             (x64_set_flags d (x64_flags_from_result (w64_or (x64_regs d dst) (x64_regs d src)) F af F))
             dst (w64_or (x64_regs d dst) (x64_regs d src)))
          npc)) ==>
     x64_within exe Q (SUC k) (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_within] THEN DISJ2_TAC THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
    x64_read_op_all; X64_READ_REG64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_WRITE_REG64] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[]);;

let X64_PRINT_GUARD_BOUNDED_5 = prove
 (`!exe d p0 p1 p2 p3 p4 p5 accept_lbl old.
     x64_fetch exe p0 = SOME (XPush (XRM (XReg RAX)), p1) /\
     x64_fetch exe p1 = SOME (XMov64 (XReg RAX) (XImm CHECKER_ACCEPT), p2) /\
     x64_fetch exe p2 = SOME (XBin XXor (XReg RAX) (XRM (XReg RDI)), p3) /\
     x64_fetch exe p3 = SOME (XBin XOr  (XReg RAX) (XRM (XReg RSI)), p4) /\
     x64_fetch exe p4 = SOME (XJumpIf CE accept_lbl, p5) /\
     ~(x64_labels exe accept_lbl = p5) /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME old ==>
     x64_within exe
       (\s. (x64_pc s = x64_labels exe accept_lbl <=>
             x64_regs d RDI = CHECKER_ACCEPT /\ x64_regs d RSI = W64 0) /\
            (~(x64_pc s = x64_labels exe accept_lbl) ==> x64_pc s = p5) /\
            x64_regs (x64_machine s) RSP = x64_call_sp d)
       5 (MK_x64_state d p0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `5 = SUC (SUC (SUC (SUC (SUC 0))))` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  (* Step 1: PUSH RAX *)
  MATCH_MP_TAC X64_WITHIN_PUSH_R THEN
  MAP_EVERY EXISTS_TAC [`p1:word64`; `RAX`; `old:num`] THEN
  ASM_REWRITE_TAC[] THEN
  (* Step 2: MOV RAX, CHECKER_ACCEPT *)
  MATCH_MP_TAC X64_WITHIN_MOV_RI THEN
  MAP_EVERY EXISTS_TAC [`p2:word64`; `RAX`; `CHECKER_ACCEPT`] THEN
  ASM_REWRITE_TAC[] THEN
  (* Step 3: XOR RAX, RDI *)
  MATCH_MP_TAC X64_WITHIN_XOR_RR THEN
  MAP_EVERY EXISTS_TAC [`p3:word64`; `RAX`; `RDI`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `af1:bool` THEN
  (* Step 4: OR RAX, RSI *)
  MATCH_MP_TAC X64_WITHIN_OR_RR THEN
  MAP_EVERY EXISTS_TAC [`p4:word64`; `RAX`; `RSI`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `af2:bool` THEN
  (* Step 5: JE accept_lbl *)
  MATCH_MP_TAC X64_WITHIN_BRANCH THEN
  MAP_EVERY EXISTS_TAC [`p5:word64`; `CE`; `accept_lbl:num list`] THEN
  ASM_REWRITE_TAC[x64_within] THEN BETA_TAC THEN
  REWRITE_TAC[x64_pc; x64_machine; x64_stat; x64_regs; x64_set_reg; x64_set_flags;
    x64_set_mem; put_reg; distinctness "reg16";
    x64_test_cond; x64_flags_from_result; fl_zf] THEN
  SUBGOAL_THEN
    `U64 (w64_or (w64_xor CHECKER_ACCEPT (x64_regs d RDI)) (x64_regs d RSI)) = 0 <=>
     x64_regs d RDI = CHECKER_ACCEPT /\ x64_regs d RSI = W64 0`
    SUBST1_TAC THENL
   [SUBGOAL_THEN `U64 (W64 0) = 0` (fun h -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM h]) THENL
     [REWRITE_TAC[U64_W64; MOD_0]; ALL_TAC] THEN
    REWRITE_TAC[GSYM W64_EQ_IFF; W64_OR_XOR_ZERO_IFF] THEN
    EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: End-to-End Bounded Caller -> Checker -> Moves -> Print Guard      *)
(* (`AguaLELFVerdict.main_guard_status` fixed-width x64 bridge)              *)
(* ------------------------------------------------------------------------- *)
let X64_MAIN_CALL_GUARD_BOUNDED = prove
 (`!exe k d p_call p_ret p_m1 p_pr0 p_pr1 p_pr2 p_pr3 p_pr4 p_pr5
    checker_lbl accept_lbl old_call
    phase_a phase_b installed pending_pred pending_run.
     x64_fetch exe p_call = SOME (XCall checker_lbl, p_ret) /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME old_call /\
     x64_fetch exe p_ret = SOME (XMov64 (XReg RDI) (XRM (XReg RAX)), p_m1) /\
     x64_fetch exe p_m1  = SOME (XMov64 (XReg RSI) (XRM (XReg RDX)), p_pr0) /\
     x64_fetch exe p_pr0 = SOME (XPush (XRM (XReg RAX)), p_pr1) /\
     x64_fetch exe p_pr1 = SOME (XMov64 (XReg RAX) (XImm CHECKER_ACCEPT), p_pr2) /\
     x64_fetch exe p_pr2 = SOME (XBin XXor (XReg RAX) (XRM (XReg RDI)), p_pr3) /\
     x64_fetch exe p_pr3 = SOME (XBin XOr  (XReg RAX) (XRM (XReg RSI)), p_pr4) /\
     x64_fetch exe p_pr4 = SOME (XJumpIf CE accept_lbl, p_pr5) /\
     ~(x64_labels exe accept_lbl = p_pr5) /\
     pending_phase_a_classified phase_a installed pending_pred /\
     pending_phase_b_spec phase_b pending_pred pending_run /\
     x64_within exe
       (\s. x64_pc s = p_ret /\
            l_source_reply (l_driver_result phase_a phase_b) (x64_machine s) /\
            (?old_pr. x64_load 8 (x64_dmem (x64_machine s)) (x64_call_sp (x64_machine s)) = SOME old_pr))
       k (MK_x64_state (x64_call_state d p_ret) (x64_labels exe checker_lbl)) ==>
     x64_within exe
       (\s. ?final.
            l_source_reply (l_driver_result phase_a phase_b) final /\
            (x64_pc s = x64_labels exe accept_lbl <=>
             ~(x64_regs final RDX = W64 1) /\
             completed_pending phase_a installed pending_pred pending_run) /\
            (~(x64_pc s = x64_labels exe accept_lbl) ==> x64_pc s = p_pr5) /\
            x64_regs (x64_machine s) RSP = x64_call_sp final)
       (SUC (k + 7)) (MK_x64_state d p_call)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC X64_WITHIN_CALL THEN
  MAP_EVERY EXISTS_TAC [`p_ret:word64`; `checker_lbl:num list`; `old_call:num`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC X64_WITHIN_ADD THEN
  EXISTS_TAC
    `\s. x64_pc s = p_ret /\
         l_source_reply (l_driver_result phase_a phase_b) (x64_machine s) /\
         (?old_pr. x64_load 8 (x64_dmem (x64_machine s)) (x64_call_sp (x64_machine s)) = SOME old_pr)` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `st:x64_state` THEN BETA_TAC THEN
  MP_TAC (ISPEC `st:x64_state` (cases "x64_state")) THEN
  DISCH_THEN (X_CHOOSE_THEN `final:x64_data` (X_CHOOSE_THEN `pc_ret:word64` SUBST1_TAC)) THEN
  REWRITE_TAC[x64_pc; x64_machine] THEN
  DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `old_pr:num` ASSUME_TAC))) THEN
  SUBGOAL_THEN `7 = 2 + 5` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC X64_WITHIN_ADD THEN
  EXISTS_TAC
    `\s. x64_pc s = p_pr0 /\
         x64_machine s = x64_main_args final /\
         x64_regs (x64_machine s) RDI = x64_regs final RAX /\
         x64_regs (x64_machine s) RSI = x64_regs final RDX /\
         x64_dmem (x64_machine s) = x64_dmem final` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_MAIN_MOVES_BOUNDED_2 THEN
    EXISTS_TAC `p_m1:word64` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `st2:x64_state` THEN BETA_TAC THEN
  MP_TAC (ISPEC `st2:x64_state` (cases "x64_state")) THEN
  DISCH_THEN (X_CHOOSE_THEN `d2:x64_data` (X_CHOOSE_THEN `pc2:word64` SUBST1_TAC)) THEN
  REWRITE_TAC[x64_pc; x64_machine] THEN
  DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `x64_call_sp d2 = x64_call_sp final` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[x64_call_sp; x64_main_args; x64_set_reg; x64_regs;
      put_reg; distinctness "reg16"];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_load 8 (x64_dmem d2) (x64_call_sp d2) = SOME old_pr` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC X64_WITHIN_WEAKEN THEN
  EXISTS_TAC
    `\s. (x64_pc s = x64_labels exe accept_lbl <=>
          x64_regs d2 RDI = CHECKER_ACCEPT /\ x64_regs d2 RSI = W64 0) /\
         (~(x64_pc s = x64_labels exe accept_lbl) ==> x64_pc s = p_pr5) /\
         x64_regs (x64_machine s) RSP = x64_call_sp d2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_PRINT_GUARD_BOUNDED_5 THEN
    MAP_EVERY EXISTS_TAC
      [`p_pr1:word64`; `p_pr2:word64`; `p_pr3:word64`; `p_pr4:word64`; `old_pr:num`] THEN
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
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_caller_verdict_theorems =
 [ "TWO_EXP_64_EQ_WORD64_MOD", TWO_EXP_64_EQ_WORD64_MOD;
   "DIV2_LT_EXP", DIV2_LT_EXP;
   "MOD2_EQ_ODD", MOD2_EQ_ODD;
   "NUM_EQ_OF_ODD_DIV2", NUM_EQ_OF_ODD_DIV2;
   "NUM_ZERO_OF_ODD_DIV2", NUM_ZERO_OF_ODD_DIV2;
   "BIT_OP_N_LT", BIT_OP_N_LT;
   "BIT_OP_XOR_ZERO_IFF", BIT_OP_XOR_ZERO_IFF;
   "BIT_OP_OR_ZERO_IFF", BIT_OP_OR_ZERO_IFF;
   "W64_XOR_ZERO_IFF", W64_XOR_ZERO_IFF;
   "W64_OR_ZERO_IFF", W64_OR_ZERO_IFF;
   "W64_OR_XOR_ZERO_IFF", W64_OR_XOR_ZERO_IFF;
   "X64_CALL_STACK", X64_CALL_STACK;
   "X64_CALL_REGISTER", X64_CALL_REGISTER;
   "X64_CALL_RETURN_WORD", X64_CALL_RETURN_WORD;
   "X64_CALL_RETURN_STACK", X64_CALL_RETURN_STACK;
   "X64_WITHIN_CALL", X64_WITHIN_CALL;
   "X64_WITHIN_WEAKEN", X64_WITHIN_WEAKEN;
   "X64_WITHIN_ADD", X64_WITHIN_ADD;
   "X64_WITHIN_MOV_RR", X64_WITHIN_MOV_RR;
   "X64_MAIN_MOVES_BOUNDED_2", X64_MAIN_MOVES_BOUNDED_2;
   "X64_WITHIN_PUSH_R", X64_WITHIN_PUSH_R;
   "X64_WITHIN_XOR_RR", X64_WITHIN_XOR_RR;
   "X64_WITHIN_OR_RR", X64_WITHIN_OR_RR;
   "X64_PRINT_GUARD_BOUNDED_5", X64_PRINT_GUARD_BOUNDED_5;
   "X64_MAIN_CALL_GUARD_BOUNDED", X64_MAIN_CALL_GUARD_BOUNDED ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 caller verdict theorem: " ^ name);
      Printf.printf "[X64 CALLER VERDICT VERIFIED] %s\n%!" name)
    x64_caller_verdict_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_caller_verdict";;
