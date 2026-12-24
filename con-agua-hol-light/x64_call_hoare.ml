(* ========================================================================= *)
(* x64_call_hoare.ml: Faithful HOL Light port of `X64FullFrame.v`,           *)
(* `X64ShortCircuit.v`, and `X64CallHoare.v`:                                *)
(*   1. Combined register+memory framing (`x64_mem_union`, `x64_mem_region`, *)
(*      `x64_full_frame`, `x64_register_part`, `X64_FULL_REFL`,              *)
(*      `X64_FULL_WEAKEN`, `X64_FULL_TRANS`, `X64_FULL_TRANS_SAME`,          *)
(*      `X64_FULL_FROM_REGISTER`, `X64_FULL_FROM_MEMORY`,                    *)
(*      `X64_FULL_REGISTER_PART`, `X64_FULL_MEMORY_PART`).                   *)
(*   2. Short-circuit branch composition with local zero-width skip labels   *)
(*      (`X64_BRANCH_APPEND_LABEL`, `X64_BRANCH_CHAIN`, `X64_BRANCH_SKIP`).  *)
(*   3. Real concrete `CALL`/`RET` Hoare composition (`X64_CALL_EFFECTS`,    *)
(*      `X64_EV_CALL_STEP`, `X64_CALL_RETURN_RULE`, `X64_CALL_EMPTY_RETURN`, *)
(*      `X64_CALL_OWNERSHIP`).                                               *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats, zero MESON.                                          *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open X64_caller_verdict;;
open X64_trampoline_exit;;
open X64_while_hoare;;
open X64_memory_frames;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Combined Register & Memory Frames (`X64FullFrame.v`)              *)
(* ------------------------------------------------------------------------- *)
let x64_mem_union = new_definition
 `x64_mem_union (A:word64->bool) (B:word64->bool) (q:word64) <=> A q \/ B q`;;

let x64_mem_region = new_definition
 `x64_mem_region (base:word64) (len:num) (q:word64) <=>
    ?j. j < len /\ q = w64_offset base j`;;

let x64_full_frame = new_definition
 `x64_full_frame (allowedRegs:reg16->bool) (allowedMem:word64->bool)
                 (before:x64_data) (after:x64_data) <=>
    (!r. ~allowedRegs r ==> x64_regs after r = x64_regs before r) /\
    (!a. ~allowedMem a ==> x64_dmem after a = x64_dmem before a)`;;

let x64_register_part = new_definition
 `x64_register_part (d:x64_data) (t:x64_data) =
    MK_x64_data (x64_regs t) (x64_stat t) (x64_dmem d)`;;

let X64_FULL_REFL = prove
 (`!A B d. x64_full_frame A B d d`,
  REWRITE_TAC[x64_full_frame]);;

let X64_FULL_WEAKEN = prove
 (`!A B A' B' d t.
     (!r. A r ==> A' r) /\ (!a. B a ==> B' a) /\ x64_full_frame A B d t ==>
     x64_full_frame A' B' d t`,
  REWRITE_TAC[x64_full_frame] THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `r:reg16`) THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `a:word64`) THEN ASM_REWRITE_TAC[]]);;

let X64_FULL_TRANS = prove
 (`!A B A' B' d t u.
     x64_full_frame A B d t /\ x64_full_frame A' B' t u ==>
     x64_full_frame (x64_reg_union A A') (x64_mem_union B B') d u`,
  REWRITE_TAC[x64_full_frame; x64_reg_union; x64_mem_union; DE_MORGAN_THM] THEN
  REPEAT STRIP_TAC THENL
   [TRANS_TAC EQ_TRANS `x64_regs t r` THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    TRANS_TAC EQ_TRANS `x64_dmem t a` THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_FULL_TRANS_SAME = prove
 (`!A B d t u.
     x64_full_frame A B d t /\ x64_full_frame A B t u ==>
     x64_full_frame A B d u`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_FULL_WEAKEN THEN
  MAP_EVERY EXISTS_TAC [`x64_reg_union A A`; `x64_mem_union B B`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_reg_union];
    REWRITE_TAC[x64_mem_union];
    MATCH_MP_TAC X64_FULL_TRANS THEN EXISTS_TAC `t:x64_data` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_FULL_FROM_REGISTER = prove
 (`!A B d t. x64_reg_frame A d t ==> x64_full_frame A B d t`,
  REWRITE_TAC[x64_reg_frame; x64_full_frame] THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[]]);;

let X64_FULL_FROM_MEMORY = prove
 (`!A B d t.
     (!r. x64_caller_scratch r ==> A r) /\
     x64_full_frame x64_caller_scratch B d t ==>
     x64_full_frame A B d t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_FULL_WEAKEN THEN
  MAP_EVERY EXISTS_TAC [`x64_caller_scratch`; `B:word64->bool`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REPEAT STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

let X64_FULL_REGISTER_PART = prove
 (`!A B d t. x64_full_frame A B d t ==> x64_reg_frame A d (x64_register_part d t)`,
  REWRITE_TAC[x64_full_frame; x64_reg_frame; x64_register_part; x64_regs; x64_dmem] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_FULL_MEMORY_PART = prove
 (`!A B d t. x64_full_frame A B d t ==> x64_full_frame x64_caller_scratch B (x64_register_part d t) t`,
  REWRITE_TAC[x64_full_frame; x64_register_part; x64_regs; x64_dmem] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 2: Short-Circuit Branch Composition (`X64ShortCircuit.v`)            *)
(* ------------------------------------------------------------------------- *)
let X64_BRANCH_APPEND_LABEL = prove
 (`!code target take name P Q.
     x64_branch_triple code target take P Q ==>
     x64_branch_triple (APPEND code [XDirLabel name]) target take P Q`,
  REWRITE_TAC[x64_branch_triple] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) k code` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_LEFT THEN EXISTS_TAC `[XDirLabel name]` THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) (k + LENGTH (code:x64_dir list)) [XDirLabel name]`
    ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_RIGHT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`;
    `k:num`; `d:x64_data`; `K:x64_state->bool`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `t:x64_data` THEN DISCH_TAC THEN
      MP_TAC (ASSUME `!t. Q t ==> x64_ev exe K (MK_x64_state t (if take then x64_labels exe target else addrOf (k + LENGTH (APPEND (code:x64_dir list) [XDirLabel name]))))`) THEN
      DISCH_THEN (MP_TAC o SPEC `t:x64_data`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_CASES_TAC `take:bool` THEN
      POP_ASSUM (fun ht -> REWRITE_TAC[ht; LENGTH_APPEND; LENGTH; ADD_CLAUSES]) THEN
      MP_TAC (SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`;
        `k + LENGTH (code:x64_dir list)`; `name:num list`; `[]:x64_dir list`]
        X64_SEG_LABEL_ZERO) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN (fun h -> REWRITE_TAC[CONJUNCT1 h])]];
    DISCH_THEN ACCEPT_TAC]);;

let X64_BRANCH_CHAIN = prove
 (`!a b target takeA takeB P Q R.
     x64_branch_triple a target takeA P Q /\
     (!d. Q d ==> if takeA then R d else x64_branch_triple b target takeB (\t. t = d) R) ==>
     x64_branch_triple (APPEND a b) target (takeA \/ takeB) P R`,
  REWRITE_TAC[x64_branch_triple] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) k a` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_LEFT THEN EXISTS_TAC `b:x64_dir list` THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) (k + LENGTH (a:x64_dir list)) b` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_RIGHT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC (ASSUME `!prog addrOf exe k d K.
    x64_host prog addrOf exe /\ x64_segment prog k a /\ P d /\
    (!t. Q t ==> x64_ev exe K (MK_x64_state t (if takeA then x64_labels exe target else addrOf (k + LENGTH (a:x64_dir list))))) ==>
    x64_ev exe K (MK_x64_state d (addrOf k))`) THEN
  DISCH_THEN (MP_TAC o SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`;
    `k:num`; `d:x64_data`; `K:x64_state->bool`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `t:x64_data` THEN DISCH_TAC THEN
      MP_TAC (ASSUME `!d. Q d ==> if takeA then R d else
        !prog addrOf exe k d' K.
          x64_host prog addrOf exe /\ x64_segment prog k b /\ d' = d /\
          (!t. R t ==> x64_ev exe K (MK_x64_state t (if takeB then x64_labels exe target else addrOf (k + LENGTH (b:x64_dir list))))) ==>
          x64_ev exe K (MK_x64_state d' (addrOf k))`) THEN
      DISCH_THEN (MP_TAC o SPEC `t:x64_data`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_CASES_TAC `takeA:bool` THENL
       [POP_ASSUM (fun ht -> REWRITE_TAC[ht] THEN DISCH_TAC THEN
          MP_TAC (ASSUME `!t. R t ==> x64_ev exe K (MK_x64_state t (if takeA \/ takeB then x64_labels exe target else addrOf (k + LENGTH (APPEND (a:x64_dir list) b))))`) THEN
          REWRITE_TAC[ht]) THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        POP_ASSUM (fun ht -> REWRITE_TAC[ht] THEN
          DISCH_THEN (MP_TAC o SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`;
            `k + LENGTH (a:x64_dir list)`; `t:x64_data`; `K:x64_state->bool`]) THEN
          ANTS_TAC THENL
           [REPEAT CONJ_TAC THENL
             [FIRST_ASSUM ACCEPT_TAC;
              FIRST_ASSUM ACCEPT_TAC;
              REFL_TAC;
              X_GEN_TAC `u:x64_data` THEN DISCH_TAC THEN
              MP_TAC (ASSUME `!t. R t ==> x64_ev exe K (MK_x64_state t (if takeA \/ takeB then x64_labels exe target else addrOf (k + LENGTH (APPEND (a:x64_dir list) b))))`) THEN
              DISCH_THEN (MP_TAC o SPEC `u:x64_data`) THEN
              ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[ht; LENGTH_APPEND; GSYM ADD_ASSOC]]];
            DISCH_THEN ACCEPT_TAC])]];
    DISCH_THEN ACCEPT_TAC]);;

let X64_BRANCH_SKIP = prove
 (`!a b skip target takeA takeB P Q R.
     x64_branch_triple a skip takeA P Q /\
     (!d. Q d ==> if takeA then R d else x64_branch_triple b target takeB (\t. t = d) R) ==>
     x64_branch_triple (APPEND a (APPEND b [XDirLabel skip])) target (~takeA /\ takeB) P R`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[x64_branch_triple] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) k a` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_LEFT THEN
    EXISTS_TAC `APPEND b [XDirLabel skip]` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) (k + LENGTH (a:x64_dir list)) (APPEND b [XDirLabel skip])`
    ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_RIGHT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC (REWRITE_RULE[x64_branch_triple]
    (ASSUME `x64_branch_triple a skip takeA P Q`)) THEN
  DISCH_THEN (MP_TAC o SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`;
    `k:num`; `d:x64_data`; `K:x64_state->bool`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `t:x64_data` THEN DISCH_TAC THEN
      MP_TAC (ASSUME `!d. Q d ==> if takeA then R d else x64_branch_triple b target takeB (\t. t = d) R`) THEN
      DISCH_THEN (MP_TAC o SPEC `t:x64_data`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_CASES_TAC `takeA:bool` THENL
       [POP_ASSUM (fun ht -> REWRITE_TAC[ht] THEN DISCH_TAC THEN
          SUBGOAL_THEN `x64_labels exe skip = addrOf (k + LENGTH (APPEND (APPEND (a:x64_dir list) b) [XDirLabel skip]))`
            SUBST1_TAC THENL
           [MATCH_MP_TAC X64_END_LABEL_ADDRESS THEN EXISTS_TAC `prog:x64_dir list` THEN
            CONJ_TAC THENL
             [FIRST_ASSUM ACCEPT_TAC;
              REWRITE_TAC[GSYM APPEND_ASSOC] THEN FIRST_ASSUM ACCEPT_TAC];
            REWRITE_TAC[GSYM APPEND_ASSOC] THEN
            MP_TAC (ASSUME `!t. R t ==> x64_ev exe K (MK_x64_state t (if ~takeA /\ takeB then x64_labels exe target else addrOf (k + LENGTH (APPEND (a:x64_dir list) (APPEND b [XDirLabel skip])))))`) THEN
            REWRITE_TAC[ht] THEN DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);
        POP_ASSUM (fun ht -> REWRITE_TAC[ht] THEN
          DISCH_THEN (MP_TAC o MATCH_MP X64_BRANCH_APPEND_LABEL) THEN
          DISCH_THEN (MP_TAC o SPEC `skip:num list`) THEN
          REWRITE_TAC[x64_branch_triple] THEN
          DISCH_THEN (MP_TAC o SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`;
            `k + LENGTH (a:x64_dir list)`; `t:x64_data`; `K:x64_state->bool`]) THEN
          ANTS_TAC THENL
           [REPEAT CONJ_TAC THENL
             [FIRST_ASSUM ACCEPT_TAC;
              FIRST_ASSUM ACCEPT_TAC;
              REFL_TAC;
              X_GEN_TAC `u:x64_data` THEN DISCH_TAC THEN
              MP_TAC (ASSUME `!t. R t ==> x64_ev exe K (MK_x64_state t (if ~takeA /\ takeB then x64_labels exe target else addrOf (k + LENGTH (APPEND (a:x64_dir list) (APPEND b [XDirLabel skip])))))`) THEN
              DISCH_THEN (MP_TAC o SPEC `u:x64_data`) THEN
              ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[ht; LENGTH_APPEND; GSYM ADD_ASSOC]]];
            DISCH_THEN ACCEPT_TAC])]];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: Concrete CALL / RET Hoare Composition (`X64CallHoare.v`)          *)
(* ------------------------------------------------------------------------- *)
let X64_CALL_EFFECTS = prove
 (`!d next.
     x64_full_frame (x64_one_reg RSP) (x64_mem_region (x64_call_sp d) 8)
       d (x64_call_state d next)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_full_frame; x64_one_reg; x64_mem_region] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `r:reg16` THEN DISCH_TAC THEN
    MATCH_MP_TAC X64_CALL_REGISTER THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `a:word64` THEN DISCH_TAC THEN
    REWRITE_TAC[x64_call_state; x64_set_mem; x64_set_reg; x64_dmem] THEN
    MATCH_MP_TAC X64_STORE_OUTSIDE THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    DISCH_TAC THEN UNDISCH_TAC `~(?j. j < 8 /\ a = w64_offset (x64_call_sp d) j)` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `j:num` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_EV_CALL_STEP = prove
 (`!exe pc npc tgt d old K.
     x64_fetch exe pc = SOME (XCall tgt, npc) /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME old /\
     x64_ev exe K (MK_x64_state (x64_call_state d npc) (x64_labels exe tgt)) ==>
     x64_ev exe K (MK_x64_state d pc)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT2 X64_EV_RULES) THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all;
                  LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[x64_write_mem_all; x64_set_reg; x64_dmem; GSYM x64_call_sp] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  MP_TAC (ASSUME `x64_ev exe K (MK_x64_state (x64_call_state d npc) (x64_labels exe tgt))`) THEN
  REWRITE_TAC[x64_call_state; x64_set_mem; x64_set_reg; x64_regs; x64_stat; x64_dmem]);;

let X64_CALL_RETURN_RULE = prove
 (`!prog addrOf exe callIdx entryIdx name body d Q K.
     x64_host prog addrOf exe /\
     x64_segment prog callIdx [XDirInstr (XCall name)] /\
     x64_segment prog entryIdx body /\
     x64_labels exe name = addrOf entryIdx /\
     (?old. x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME old) /\
     x64_return_triple exe (addrOf entryIdx) (addrOf (SUC callIdx))
       (\t. t = x64_call_state d (addrOf (SUC callIdx))) Q /\
     (!t. Q t ==> x64_ev exe K (MK_x64_state t (addrOf (SUC callIdx)))) ==>
     x64_ev exe K (MK_x64_state d (addrOf callIdx))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_EV_CALL_STEP THEN
  MAP_EVERY EXISTS_TAC [`addrOf (SUC callIdx):word64`; `name:num list`; `old:num`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[]:x64_dir list`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[] THEN
    MP_TAC (REWRITE_RULE[x64_return_triple]
      (ASSUME `x64_return_triple exe (addrOf entryIdx) (addrOf (SUC callIdx))
                 (\t. t = x64_call_state d (addrOf (SUC callIdx))) Q`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [REFL_TAC; FIRST_ASSUM ACCEPT_TAC]]);;

let X64_CALL_EMPTY_RETURN = prove
 (`!prog addrOf exe callIdx entryIdx name d K.
     x64_host prog addrOf exe /\
     x64_segment prog callIdx [XDirInstr (XCall name)] /\
     x64_segment prog entryIdx [XDirInstr XRet] /\
     x64_labels exe name = addrOf entryIdx /\
     (?old. x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME old) /\
     (!t. x64_full_frame (x64_one_reg RSP) (x64_mem_region (x64_call_sp d) 8) d t /\
          x64_regs t RSP = x64_regs d RSP ==>
          x64_ev exe K (MK_x64_state t (addrOf (SUC callIdx)))) ==>
     x64_ev exe K (MK_x64_state d (addrOf callIdx))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x64_fetch exe (addrOf entryIdx) = SOME (XRet, addrOf (SUC entryIdx))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[]:x64_dir list`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC X64_CALL_RETURN_RULE THEN
  MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `entryIdx:num`;
    `name:num list`; `[XDirInstr XRet]`;
    `\t. t = x64_set_reg (x64_call_state d (addrOf (SUC callIdx))) RSP
               (w64_add (x64_regs (x64_call_state d (addrOf (SUC callIdx))) RSP) (W64 8)) /\
         x64_regs t RSP = w64_add (x64_regs (x64_call_state d (addrOf (SUC callIdx))) RSP) (W64 8) /\
         x64_regs t RAX = x64_regs (x64_call_state d (addrOf (SUC callIdx))) RAX /\
         x64_regs t RDX = x64_regs (x64_call_state d (addrOf (SUC callIdx))) RDX /\
         x64_dmem t = x64_dmem (x64_call_state d (addrOf (SUC callIdx)))`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    EXISTS_TAC `old:num` THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_RETURN_INSTRUCTION THEN
    EXISTS_TAC `addrOf (SUC entryIdx):word64` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[X64_CALL_RETURN_WORD]];
    X_GEN_TAC `t:x64_data` THEN BETA_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC X64_FULL_TRANS_SAME THEN
      EXISTS_TAC `x64_call_state d (addrOf (SUC callIdx))` THEN CONJ_TAC THENL
       [REWRITE_TAC[X64_CALL_EFFECTS];
        MATCH_MP_TAC X64_FULL_FROM_REGISTER THEN
        ASM_REWRITE_TAC[X64_RF_REG]];
      ASM_REWRITE_TAC[X64_CALL_STACK; X64_CALL_RETURN_STACK]]]);;

let X64_CALL_OWNERSHIP = prove
 (`!d next. x64_preserves_ownership (x64_dmem d) (x64_dmem (x64_call_state d next))`,
  REWRITE_TAC[x64_call_state; x64_set_mem; x64_set_reg; x64_dmem; X64_STORE_OWNERSHIP]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_call_hoare_theorems =
 [ "X64_FULL_REFL", X64_FULL_REFL;
   "X64_FULL_WEAKEN", X64_FULL_WEAKEN;
   "X64_FULL_TRANS", X64_FULL_TRANS;
   "X64_FULL_TRANS_SAME", X64_FULL_TRANS_SAME;
   "X64_FULL_FROM_REGISTER", X64_FULL_FROM_REGISTER;
   "X64_FULL_FROM_MEMORY", X64_FULL_FROM_MEMORY;
   "X64_FULL_REGISTER_PART", X64_FULL_REGISTER_PART;
   "X64_FULL_MEMORY_PART", X64_FULL_MEMORY_PART;
   "X64_BRANCH_APPEND_LABEL", X64_BRANCH_APPEND_LABEL;
   "X64_BRANCH_CHAIN", X64_BRANCH_CHAIN;
   "X64_BRANCH_SKIP", X64_BRANCH_SKIP;
   "X64_CALL_EFFECTS", X64_CALL_EFFECTS;
   "X64_EV_CALL_STEP", X64_EV_CALL_STEP;
   "X64_CALL_RETURN_RULE", X64_CALL_RETURN_RULE;
   "X64_CALL_EMPTY_RETURN", X64_CALL_EMPTY_RETURN;
   "X64_CALL_OWNERSHIP", X64_CALL_OWNERSHIP ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 call Hoare theorem: " ^ name);
      Printf.printf "[X64 CALL HOARE VERIFIED] %s\n%!" name)
    x64_call_hoare_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_call_hoare";;
