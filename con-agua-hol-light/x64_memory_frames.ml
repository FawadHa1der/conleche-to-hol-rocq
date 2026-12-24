(* ========================================================================= *)
(* x64_memory_frames.ml: Faithful HOL Light port of `X64RegFrame.v`,         *)
(* `X64MemoryFrames.v`, `X64MemoryOwnership.v`, and `X64StackHoare.v`:       *)
(*   1. Register-set framing (`x64_one_reg`, `x64_reg_union`,                *)
(*      `x64_reg_frame`, `x64_reg_value`, `X64_RF_*`, `X64_RV_*`,            *)
(*      `X64_RF_CALLER_SCRATCH`).                                            *)
(*   2. Byte-level word-array / disjoint-word separation directly on         *)
(*      fixed-width `word64` wrapping addresses (`X64_LOAD_EXT`,             *)
(*      `x64_disjoint_words`, `X64_STORE_PRESERVES_DISJOINT_WORD`,           *)
(*      `X64_ARRAY_WORDS_DISJOINT`, `X64_STORE_PRESERVES_OTHER_ARRAY_WORD`,  *)
(*      `X64_PUT_BYTE_PRESERVES_OWNED`, `X64_STORE_PRESERVES_OWNED`).        *)
(*   3. Byte-level memory ownership (`x64_owned`, `x64_preserves_ownership`, *)
(*      `X64_LOAD_OWNED`, `X64_STORE_OWNERSHIP`, `X64_OWNERSHIP_LOAD`,       *)
(*      `X64_STORE_PRESERVES_LOAD_OWNERSHIP`).                               *)
(*   4. Concrete `PUSH` and `POP` Hoare triples (`X64_PUSH_REG_INSTRUCTION`, *)
(*      `X64_PUSH_IMM_INSTRUCTION`, `X64_POP_INSTRUCTION`, `X64_POP_EFFECTS`,*)
(*      `X64_POP_VALUE`, `X64_POP_STACK`, `X64_PUSH_OWNERSHIP`).             *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats, zero MESON.                                          *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open X64_while_hoare;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Register-Set Frames (`X64RegFrame.v`)                             *)
(* ------------------------------------------------------------------------- *)
let x64_one_reg = new_definition
 `x64_one_reg (r:reg16) (q:reg16) <=> q = r`;;

let x64_reg_union = new_definition
 `x64_reg_union (A:reg16->bool) (B:reg16->bool) (q:reg16) <=> A q \/ B q`;;

let x64_caller_scratch = new_definition
 `x64_caller_scratch (r:reg16) <=>
    r = RAX \/ r = RCX \/ r = RDX \/ r = RSI \/ r = RDI \/
    r = R8 \/ r = R9 \/ r = R10 \/ r = R11`;;

let x64_reg_frame = new_definition
 `x64_reg_frame (allowed:reg16->bool) (before:x64_data) (after:x64_data) <=>
    (!r. ~allowed r ==> x64_regs after r = x64_regs before r) /\
    x64_dmem after = x64_dmem before`;;

let x64_reg_value = new_definition
 `x64_reg_value (allowed:reg16->bool) (before:x64_data) (after:x64_data)
                (dst:reg16) (v:word64) <=>
    x64_reg_frame allowed before after /\ x64_regs after dst = v`;;

let X64_RF_REFL = prove
 (`!A d. x64_reg_frame A d d`,
  REWRITE_TAC[x64_reg_frame]);;

let X64_RF_WEAKEN = prove
 (`!A B d t. (!q. A q ==> B q) /\ x64_reg_frame A d t ==> x64_reg_frame B d t`,
  REWRITE_TAC[x64_reg_frame] THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `r:reg16`) THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;

let X64_RF_TRANS = prove
 (`!A B d t u.
     x64_reg_frame A d t /\ x64_reg_frame B t u ==>
     x64_reg_frame (x64_reg_union A B) d u`,
  REWRITE_TAC[x64_reg_frame; x64_reg_union; DE_MORGAN_THM] THEN
  REPEAT STRIP_TAC THENL
   [TRANS_TAC EQ_TRANS `x64_regs t r` THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[]]);;

let X64_RF_FLAGS = prove
 (`!A d f. x64_reg_frame A d (x64_set_flags d f)`,
  REWRITE_TAC[x64_reg_frame; x64_set_flags; x64_regs; x64_dmem]);;

let X64_RF_REG = prove
 (`!d r v. x64_reg_frame (x64_one_reg r) d (x64_set_reg d r v)`,
  REWRITE_TAC[x64_reg_frame; x64_one_reg; x64_set_reg; x64_regs; x64_dmem] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PUT_REG_OTHER THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_RV_REG = prove
 (`!d r v. x64_reg_value (x64_one_reg r) d (x64_set_reg d r v) r v`,
  REWRITE_TAC[x64_reg_value; X64_RF_REG; x64_set_reg; x64_regs; PUT_REG_SAME]);;

let X64_RV_REG_FLAGS = prove
 (`!d f r v. x64_reg_value (x64_one_reg r) d (x64_set_reg (x64_set_flags d f) r v) r v`,
  REWRITE_TAC[x64_reg_value; x64_reg_frame; x64_one_reg;
              x64_set_reg; x64_set_flags; x64_regs; x64_dmem; PUT_REG_SAME] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PUT_REG_OTHER THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_RV_FLAGS_REG = prove
 (`!d f r v. x64_reg_value (x64_one_reg r) d (x64_set_flags (x64_set_reg d r v) f) r v`,
  REWRITE_TAC[x64_reg_value; x64_reg_frame; x64_one_reg;
              x64_set_reg; x64_set_flags; x64_regs; x64_dmem; PUT_REG_SAME] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PUT_REG_OTHER THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_RV_WEAKEN = prove
 (`!A B d t r v. (!q. A q ==> B q) /\ x64_reg_value A d t r v ==> x64_reg_value B d t r v`,
  REWRITE_TAC[x64_reg_value] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC X64_RF_WEAKEN THEN EXISTS_TAC `A:reg16->bool` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

let X64_RF_CALLER_SCRATCH = prove
 (`!A d t.
     (!q. A q ==> x64_caller_scratch q) /\ x64_reg_frame A d t ==>
     x64_reg_frame x64_caller_scratch d t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_RF_WEAKEN THEN
  EXISTS_TAC `A:reg16->bool` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 2: Byte-Level Memory Separation & Array Framing (`X64MemoryFrames.v`)*)
(* ------------------------------------------------------------------------- *)
let X64_LOAD_EXT = prove
 (`!n m m' a.
     (!i. i < n ==> m (w64_offset a i) = m' (w64_offset a i)) ==>
     x64_load n m a = x64_load n m' a`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[x64_load] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(m:word64->byte8 option) a = m' a` SUBST1_TAC THENL
   [FIRST_ASSUM (MP_TAC o SPEC `0`) THEN REWRITE_TAC[LT_0; W64_OFFSET_0]; ALL_TAC] THEN
  SUBGOAL_THEN `x64_load n m (w64_add a (W64 1)) = x64_load n m' (w64_add a (W64 1))`
    SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[W64_OFFSET_SUC] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[LT_SUC];
    REFL_TAC]);;

let x64_disjoint_words = new_definition
 `x64_disjoint_words (a:word64) (b:word64) <=>
    !i j. i < 8 /\ j < 8 ==> ~(w64_offset a i = w64_offset b j)`;;

let X64_DISJOINT_WORDS_SYM = prove
 (`!a b. x64_disjoint_words a b ==> x64_disjoint_words b a`,
  REWRITE_TAC[x64_disjoint_words] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`j:num`; `i:num`]) THEN
  ASM_REWRITE_TAC[]);;

let X64_STORE_PRESERVES_DISJOINT_WORD = prove
 (`!m a b v.
     x64_disjoint_words a b ==>
     x64_load 8 (x64_store 8 m a (U64 v)) b = x64_load 8 m b`,
  REWRITE_TAC[x64_disjoint_words] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC X64_LOAD_EXT THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC X64_STORE_OUTSIDE THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  DISCH_THEN (fun heq ->
    FIRST_X_ASSUM (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
    ASM_REWRITE_TAC[SYM heq]));;

let X64_ARRAY_WORDS_DISJOINT = prove
 (`!base i j.
     8 * SUC i <= WORD64_MOD /\ 8 * SUC j <= WORD64_MOD /\ ~(i = j) ==>
     x64_disjoint_words (w64_offset base (8 * i)) (w64_offset base (8 * j))`,
  REWRITE_TAC[x64_disjoint_words; W64_OFFSET_ADD] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `8 * i + i' < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `8 * SUC i` THEN CONJ_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES] THEN GEN_REWRITE_TAC RAND_CONV [ADD_SYM] THEN
      REWRITE_TAC[LT_ADD_LCANCEL] THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `8 * j + j' < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `8 * SUC j` THEN CONJ_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES] THEN GEN_REWRITE_TAC RAND_CONV [ADD_SYM] THEN
      REWRITE_TAC[LT_ADD_LCANCEL] THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `8 * i + i' = 8 * j + j'` ASSUME_TAC THENL
   [MATCH_MP_TAC W64_OFFSET_INJ THEN EXISTS_TAC `base:word64` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!a b x y. a < b /\ x < 8 ==> ~(8 * a + x = 8 * b + y)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `8 * a + x < 8 * b + y` MP_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `8 * SUC a` THEN CONJ_TAC THENL
       [REWRITE_TAC[MULT_CLAUSES] THEN GEN_REWRITE_TAC RAND_CONV [ADD_SYM] THEN
        REWRITE_TAC[LT_ADD_LCANCEL] THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `8 * b` THEN REWRITE_TAC[LE_ADD] THEN
        REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
        REWRITE_TAC[LE_SUC_LT] THEN FIRST_ASSUM ACCEPT_TAC];
      ASM_REWRITE_TAC[LT_REFL]];
    ALL_TAC] THEN
  DISJ_CASES_TAC (REWRITE_RULE[LE_LT] (SPECL [`i:num`; `j:num`] LE_CASES)) THENL
   [POP_ASSUM (DISJ_CASES_THEN ASSUME_TAC) THENL
     [FIRST_X_ASSUM (MP_TAC o SPECL [`i:num`; `j:num`; `i':num`; `j':num`]) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `~((i:num) = j)` THEN ASM_REWRITE_TAC[]];
    POP_ASSUM (DISJ_CASES_THEN ASSUME_TAC) THENL
     [FIRST_X_ASSUM (MP_TAC o SPECL [`j:num`; `i:num`; `j':num`; `i':num`]) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `~((i:num) = j)` THEN ASM_REWRITE_TAC[]]]);;

let X64_STORE_PRESERVES_OTHER_ARRAY_WORD = prove
 (`!m base i j v.
     8 * SUC i <= WORD64_MOD /\ 8 * SUC j <= WORD64_MOD /\ ~(i = j) ==>
     x64_load 8 (x64_store 8 m (w64_offset base (8 * i)) (U64 v)) (w64_offset base (8 * j)) =
     x64_load 8 m (w64_offset base (8 * j))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_STORE_PRESERVES_DISJOINT_WORD THEN
  MATCH_MP_TAC X64_ARRAY_WORDS_DISJOINT THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_PUT_BYTE_PRESERVES_OWNED = prove
 (`!m a b q old. m q = SOME old ==> ?v. put_byte m a b q = SOME v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[put_byte] THEN
  ASM_CASES_TAC `q = (a:word64)` THEN ASM_REWRITE_TAC[] THENL
   [EXISTS_TAC `b:byte8` THEN REFL_TAC;
    EXISTS_TAC `old:byte8` THEN REFL_TAC]);;

let X64_STORE_PRESERVES_OWNED = prove
 (`!n m a v q old. m q = SOME old ==> ?b. x64_store n m a v q = SOME b`,
  INDUCT_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC[x64_store] THENL
   [EXISTS_TAC `old:byte8` THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC (SPECL [`m:word64->byte8 option`; `a:word64`; `B8 v`; `q:word64`; `old:byte8`]
      X64_PUT_BYTE_PRESERVES_OWNED) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN (X_CHOOSE_THEN `b0:byte8` ASSUME_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `b0:byte8` THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: Byte-Level Memory Ownership (`X64MemoryOwnership.v`)              *)
(* ------------------------------------------------------------------------- *)
let x64_owned = new_definition
 `x64_owned (m:word64->byte8 option) (a:word64) <=> ?b. m a = SOME b`;;

let x64_preserves_ownership = new_definition
 `x64_preserves_ownership (m:word64->byte8 option) (m':word64->byte8 option) <=>
    !a. x64_owned m a ==> x64_owned m' a`;;

let X64_OPTION_CASES = prove
 (`!(x:A option). x = NONE \/ (?v. x = SOME v)`,
  MATCH_MP_TAC option_INDUCT THEN CONJ_TAC THENL
   [DISJ1_TAC THEN REFL_TAC;
    GEN_TAC THEN DISJ2_TAC THEN EXISTS_TAC `a:A` THEN REFL_TAC]);;

let X64_LOAD_OWNED = prove
 (`!n m a.
     (?v. x64_load n m a = SOME v) <=>
     (!i. i < n ==> x64_owned m (w64_offset a i))`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[x64_load] THENL
   [EQ_TAC THENL
     [DISCH_TAC THEN X_GEN_TAC `i:num` THEN REWRITE_TAC[LT];
      DISCH_TAC THEN EXISTS_TAC `0` THEN REFL_TAC];
    EQ_TAC THENL
     [DISCH_THEN (X_CHOOSE_THEN `v:num` ASSUME_TAC) THEN
      DISJ_CASES_TAC (ISPEC `(m:word64->byte8 option) a` X64_OPTION_CASES) THENL
       [POP_ASSUM (fun h -> MP_TAC (REWRITE_RULE[h; option_DISTINCT]
          (ASSUME `(match m a, x64_load n m (w64_add a (W64 1)) with
                    | SOME b, SOME v -> SOME (U8 b + 256 * v)
                    | _ -> NONE) = SOME v`))) THEN
        REWRITE_TAC[];
        POP_ASSUM (X_CHOOSE_THEN `b:byte8` ASSUME_TAC) THEN
        DISJ_CASES_TAC (ISPEC `x64_load n m (w64_add a (W64 1))` X64_OPTION_CASES) THENL
         [POP_ASSUM (fun h -> MP_TAC (REWRITE_RULE[h; ASSUME `(m:word64->byte8 option) a = SOME b`; option_DISTINCT]
            (ASSUME `(match m a, x64_load n m (w64_add a (W64 1)) with
                      | SOME b, SOME v -> SOME (U8 b + 256 * v)
                      | _ -> NONE) = SOME v`))) THEN
          REWRITE_TAC[];
          POP_ASSUM (X_CHOOSE_THEN `z:num` ASSUME_TAC) THEN
          INDUCT_TAC THENL
           [DISCH_TAC THEN REWRITE_TAC[W64_OFFSET_0; x64_owned] THEN
            EXISTS_TAC `b:byte8` THEN FIRST_ASSUM ACCEPT_TAC;
            DISCH_TAC THEN REWRITE_TAC[GSYM W64_OFFSET_SUC] THEN
            MP_TAC (SPECL [`m:word64->byte8 option`; `w64_add a (W64 1)`]
              (ASSUME `!m a. (?v. x64_load n m a = SOME v) <=>
                             (!i. i < n ==> x64_owned m (w64_offset a i))`)) THEN
            DISCH_THEN (fun h ->
              MP_TAC (EQ_MP h (EXISTS (`?v. x64_load n m (w64_add a (W64 1)) = SOME v`, `z:num`)
                (ASSUME `x64_load n m (w64_add a (W64 1)) = SOME z`)))) THEN
            DISCH_THEN MATCH_MP_TAC THEN
            MP_TAC (ASSUME `SUC i < SUC n`) THEN REWRITE_TAC[LT_SUC]]]];
      DISCH_TAC THEN
      SUBGOAL_THEN `x64_owned m a` MP_TAC THENL
       [GEN_REWRITE_TAC RAND_CONV [GSYM W64_OFFSET_0] THEN
        FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LT_0]; ALL_TAC] THEN
      REWRITE_TAC[x64_owned] THEN
      DISCH_THEN (X_CHOOSE_THEN `b:byte8` ASSUME_TAC) THEN
      SUBGOAL_THEN `?z. x64_load n m (w64_add a (W64 1)) = SOME z` MP_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        REWRITE_TAC[W64_OFFSET_SUC] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[LT_SUC]; ALL_TAC] THEN
      DISCH_THEN (X_CHOOSE_THEN `z:num` ASSUME_TAC) THEN
      EXISTS_TAC `U8 b + 256 * z` THEN
      ASM_REWRITE_TAC[]]]);;

let X64_OWNERSHIP_REFL = prove
 (`!m. x64_preserves_ownership m m`,
  REWRITE_TAC[x64_preserves_ownership]);;

let X64_OWNERSHIP_TRANS = prove
 (`!m1 m2 m3.
     x64_preserves_ownership m1 m2 /\ x64_preserves_ownership m2 m3 ==>
     x64_preserves_ownership m1 m3`,
  REWRITE_TAC[x64_preserves_ownership] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

let X64_STORE_OWNERSHIP = prove
 (`!n m a v. x64_preserves_ownership m (x64_store n m a v)`,
  REWRITE_TAC[x64_preserves_ownership; x64_owned] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC X64_STORE_PRESERVES_OWNED THEN EXISTS_TAC `b:byte8` THEN
  FIRST_ASSUM ACCEPT_TAC);;

let X64_OWNERSHIP_LOAD = prove
 (`!n m m' a.
     x64_preserves_ownership m m' /\ (?v. x64_load n m a = SOME v) ==>
     ?v. x64_load n m' a = SOME v`,
  REWRITE_TAC[X64_LOAD_OWNED; x64_preserves_ownership] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

let X64_STORE_PRESERVES_LOAD_OWNERSHIP = prove
 (`!n k m a b v old.
     x64_load n m a = SOME old ==>
     ?newv. x64_load n (x64_store k m b v) a = SOME newv`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_OWNERSHIP_LOAD THEN
  EXISTS_TAC `m:word64->byte8 option` THEN CONJ_TAC THENL
   [REWRITE_TAC[X64_STORE_OWNERSHIP];
    EXISTS_TAC `old:num` THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: Concrete PUSH / POP Stack Hoare Rules (`X64StackHoare.v`)         *)
(* ------------------------------------------------------------------------- *)
let x64_push_sp = new_definition
 `x64_push_sp (d:x64_data) = w64_sub (x64_regs d RSP) (W64 8)`;;

let x64_push_state = new_definition
 `x64_push_state (d:x64_data) (v:word64) =
    x64_set_reg (x64_set_mem d (x64_store 8 (x64_dmem d) (x64_push_sp d) (U64 v)))
                RSP (x64_push_sp d)`;;

let x64_pop_state = new_definition
 `x64_pop_state (d:x64_data) (r:reg16) (v:word64) =
    x64_set_reg (x64_set_reg d RSP (w64_add (x64_regs d RSP) (W64 8))) r v`;;

let X64_W64_MOD_8 = prove
 (`!v. W64 (U64 v MOD bytes_modulus 8) = v`,
  GEN_TAC THEN REWRITE_TAC[BYTES_MODULUS_8] THEN
  SUBGOAL_THEN `U64 v MOD WORD64_MOD = U64 v` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[U64_LT];
    REWRITE_TAC[W64_U64]]);;

let X64_PUSH_REG_INSTRUCTION = prove
 (`!d r old.
     x64_load 8 (x64_dmem d) (x64_push_sp d) = SOME old ==>
     x64_triple [XDirInstr (XPush (XRM (XReg r)))]
       (\t. t = d) (\t. t = x64_push_state d (x64_regs d r))`,
  REWRITE_TAC[x64_triple; LENGTH; ADD_CLAUSES] THEN REPEAT STRIP_TAC THEN
  SUBST_ALL_TAC (ASSUME `d' = (d:x64_data)`) THEN
  MATCH_MP_TAC (CONJUNCT2 X64_EV_RULES) THEN
  SUBGOAL_THEN `x64_fetch exe (addrOf k) = SOME (XPush (XRM (XReg r)), addrOf (SUC k))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[]:x64_dir list`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
                  x64_read_op_all; x64_read_rm_all; x64_write_mem_all;
                  X64_W64_MOD_8; GSYM x64_push_sp; LET_DEF; LET_END_DEF] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[x64_push_state]);;

let X64_PUSH_IMM_INSTRUCTION = prove
 (`!d v old.
     x64_load 8 (x64_dmem d) (x64_push_sp d) = SOME old ==>
     x64_triple [XDirInstr (XPush (XImm v))]
       (\t. t = d) (\t. t = x64_push_state d v)`,
  REWRITE_TAC[x64_triple; LENGTH; ADD_CLAUSES] THEN REPEAT STRIP_TAC THEN
  SUBST_ALL_TAC (ASSUME `d' = (d:x64_data)`) THEN
  MATCH_MP_TAC (CONJUNCT2 X64_EV_RULES) THEN
  SUBGOAL_THEN `x64_fetch exe (addrOf k) = SOME (XPush (XImm v), addrOf (SUC k))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[]:x64_dir list`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
                  x64_read_op_all; x64_write_mem_all;
                  GSYM x64_push_sp; LET_DEF; LET_END_DEF] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[x64_push_state]);;

let X64_POP_INSTRUCTION = prove
 (`!d r v.
     x64_load 8 (x64_dmem d) (x64_regs d RSP) = SOME (U64 v) ==>
     x64_triple [XDirInstr (XPop (XReg r))]
       (\t. t = d) (\t. t = x64_pop_state d r v)`,
  REWRITE_TAC[x64_triple; LENGTH; ADD_CLAUSES] THEN REPEAT STRIP_TAC THEN
  SUBST_ALL_TAC (ASSUME `d' = (d:x64_data)`) THEN
  MATCH_MP_TAC (CONJUNCT2 X64_EV_RULES) THEN
  SUBGOAL_THEN `x64_fetch exe (addrOf k) = SOME (XPop (XReg r), addrOf (SUC k))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[]:x64_dir list`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
                  x64_read_mem_all; x64_write_rm_all;
                  W64_U64; X64_W64_MOD_8; LET_DEF; LET_END_DEF] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[x64_pop_state]);;

let X64_POP_EFFECTS = prove
 (`!d r v. x64_reg_frame (x64_reg_union (x64_one_reg RSP) (x64_one_reg r)) d (x64_pop_state d r v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_pop_state] THEN
  MATCH_MP_TAC X64_RF_TRANS THEN
  EXISTS_TAC `x64_set_reg d RSP (w64_add (x64_regs d RSP) (W64 8))` THEN
  REWRITE_TAC[X64_RF_REG]);;

let X64_POP_VALUE = prove
 (`!d r v. x64_regs (x64_pop_state d r v) r = v`,
  REWRITE_TAC[x64_pop_state; x64_set_reg; x64_regs; PUT_REG_SAME]);;

let X64_POP_STACK = prove
 (`!d r v. ~(r = RSP) ==> x64_regs (x64_pop_state d r v) RSP = w64_add (x64_regs d RSP) (W64 8)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_pop_state; x64_set_reg; x64_regs; put_reg] THEN
  COND_CASES_TAC THENL
   [UNDISCH_TAC `~(r = RSP)` THEN ASM_REWRITE_TAC[];
    REFL_TAC]);;

let X64_PUSH_OWNERSHIP = prove
 (`!d v. x64_preserves_ownership (x64_dmem d) (x64_dmem (x64_push_state d v))`,
  REWRITE_TAC[x64_push_state; x64_set_reg; x64_set_mem; x64_dmem; X64_STORE_OWNERSHIP]);;

let X64_PUSH_LOAD_TOP = prove
 (`!d v. x64_load 8 (x64_dmem (x64_push_state d v)) (x64_regs (x64_push_state d v) RSP) = SOME (U64 v)`,
  REWRITE_TAC[x64_push_state; x64_set_reg; x64_set_mem; x64_dmem; x64_regs; PUT_REG_SAME;
              X64_LOAD_STORE_WORD]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_memory_frames_theorems =
 [ "X64_RF_REFL", X64_RF_REFL;
   "X64_RF_WEAKEN", X64_RF_WEAKEN;
   "X64_RF_TRANS", X64_RF_TRANS;
   "X64_RF_FLAGS", X64_RF_FLAGS;
   "X64_RF_REG", X64_RF_REG;
   "X64_RV_REG", X64_RV_REG;
   "X64_RV_REG_FLAGS", X64_RV_REG_FLAGS;
   "X64_RV_FLAGS_REG", X64_RV_FLAGS_REG;
   "X64_RV_WEAKEN", X64_RV_WEAKEN;
   "X64_RF_CALLER_SCRATCH", X64_RF_CALLER_SCRATCH;
   "X64_LOAD_EXT", X64_LOAD_EXT;
   "X64_DISJOINT_WORDS_SYM", X64_DISJOINT_WORDS_SYM;
   "X64_STORE_PRESERVES_DISJOINT_WORD", X64_STORE_PRESERVES_DISJOINT_WORD;
   "X64_ARRAY_WORDS_DISJOINT", X64_ARRAY_WORDS_DISJOINT;
   "X64_STORE_PRESERVES_OTHER_ARRAY_WORD", X64_STORE_PRESERVES_OTHER_ARRAY_WORD;
   "X64_PUT_BYTE_PRESERVES_OWNED", X64_PUT_BYTE_PRESERVES_OWNED;
   "X64_STORE_PRESERVES_OWNED", X64_STORE_PRESERVES_OWNED;
   "X64_LOAD_OWNED", X64_LOAD_OWNED;
   "X64_OWNERSHIP_REFL", X64_OWNERSHIP_REFL;
   "X64_OWNERSHIP_TRANS", X64_OWNERSHIP_TRANS;
   "X64_STORE_OWNERSHIP", X64_STORE_OWNERSHIP;
   "X64_OWNERSHIP_LOAD", X64_OWNERSHIP_LOAD;
   "X64_STORE_PRESERVES_LOAD_OWNERSHIP", X64_STORE_PRESERVES_LOAD_OWNERSHIP;
   "X64_W64_MOD_8", X64_W64_MOD_8;
   "X64_PUSH_REG_INSTRUCTION", X64_PUSH_REG_INSTRUCTION;
   "X64_PUSH_IMM_INSTRUCTION", X64_PUSH_IMM_INSTRUCTION;
   "X64_POP_INSTRUCTION", X64_POP_INSTRUCTION;
   "X64_POP_EFFECTS", X64_POP_EFFECTS;
   "X64_POP_VALUE", X64_POP_VALUE;
   "X64_POP_STACK", X64_POP_STACK;
   "X64_PUSH_OWNERSHIP", X64_PUSH_OWNERSHIP;
   "X64_PUSH_LOAD_TOP", X64_PUSH_LOAD_TOP ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 memory frames theorem: " ^ name);
      Printf.printf "[X64 MEMORY FRAMES VERIFIED] %s\n%!" name)
    x64_memory_frames_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_memory_frames";;
