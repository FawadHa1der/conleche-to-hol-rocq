(* ========================================================================= *)
(* x64_while_hoare.ml: Faithful HOL Light port of `X64Hoare.v`,              *)
(* `X64BranchHoare.v`, `X64WhileHoare.v`, and `X64WhileRecursion.v`:         *)
(*   1. Segment splitting (`X64_SEG_APP_LEFT`, `X64_SEG_APP_RIGHT`) and      *)
(*      zero-width label address laws (`X64_SEG_LABEL_ZERO`,                 *)
(*      `X64_END_LABEL_ADDRESS`) directly on `x64_host` / `x64_segment`.     *)
(*   2. Sequential and branch Hoare triples (`x64_triple`,                   *)
(*      `x64_branch_triple`, `X64_TRIPLE_SEQ`, `X64_TRIPLE_WEAKEN`,          *)
(*      `X64_BRANCH_WEAKEN`, `X64_BRANCH_JUMP`).                             *)
(*   3. Full concrete loop layout rules (`x64_while_code`,                   *)
(*      `X64_WHILE_HEAD_ADDRESS`, `X64_WHILE_FINISH_ADDRESS`,                *)
(*      `X64_WHILE_FALSE`, `X64_WHILE_CONDITION_EXIT`, `X64_WHILE_BODY_EXIT`,*)
(*      `X64_WHILE_BODY_BREAK`, `X64_WHILE_FUEL_EXIT`, `X64_WHILE_ITERATION`).*)
(*   4. Inductive variant-guided loop termination & invariant preservation   *)
(*      (`X64_WHILE_LOOP_INDUCT`).                                           *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats, zero MESON.                                          *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Segment splitting and label-address algebra on `x64_host`         *)
(* ------------------------------------------------------------------------- *)
let X64_SEG_APP_LEFT = prove
 (`!(prog:x64_dir list) k (a:x64_dir list) (b:x64_dir list).
     x64_segment prog k (APPEND a b) ==> x64_segment prog k a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_segment; LENGTH_APPEND] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `k + LENGTH (a:x64_dir list) + LENGTH (b:x64_dir list)` THEN
    ASM_REWRITE_TAC[ADD_ASSOC; LE_ADD];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `i < LENGTH (a:x64_dir list) + LENGTH (b:x64_dir list)` ASSUME_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `LENGTH (a:x64_dir list)` THEN
      ASM_REWRITE_TAC[LE_ADD]; ALL_TAC] THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC EL_APPEND_L THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_SEG_APP_RIGHT = prove
 (`!(prog:x64_dir list) k (a:x64_dir list) (b:x64_dir list).
     x64_segment prog k (APPEND a b) ==> x64_segment prog (k + LENGTH a) b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_segment; LENGTH_APPEND] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[GSYM ADD_ASSOC];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `LENGTH (a:x64_dir list) + i < LENGTH (a:x64_dir list) + LENGTH (b:x64_dir list)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LT_ADD_LCANCEL]; ALL_TAC] THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `LENGTH (a:x64_dir list) + i`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ADD_ASSOC; EL_APPEND_R]]);;

let X64_SEG_LABEL_ZERO = prove
 (`!prog addrOf exe k lbl rest.
     x64_host prog addrOf exe /\ x64_segment prog k (CONS (XDirLabel lbl) rest) ==>
     addrOf (SUC k) = addrOf k /\ x64_labels exe lbl = addrOf k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_host; x64_segment; LENGTH] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`k:num`; `lbl:num list`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `k + SUC (LENGTH (rest:x64_dir list))` THEN
      ASM_REWRITE_TAC[ADD_CLAUSES; LT_SUC_LE; LE_ADD];
      FIRST_X_ASSUM (MP_TAC o SPEC `0`) THEN REWRITE_TAC[LT_0; ADD_CLAUSES; EL; HD]];
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let X64_END_LABEL_ADDRESS = prove
 (`!prog addrOf exe k a lbl.
     x64_host prog addrOf exe /\ x64_segment prog k (APPEND a [XDirLabel lbl]) ==>
     x64_labels exe lbl = addrOf (k + LENGTH (APPEND a [XDirLabel lbl]))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) (k + LENGTH (a:x64_dir list)) [XDirLabel lbl]` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_RIGHT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH; ADD_CLAUSES] THEN
  MATCH_MP_TAC X64_SEG_LABEL THEN
  MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[]:x64_dir list`] THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 2: Sequential and Branch Hoare Triples (`X64Hoare`, `X64BranchHoare`)*)
(* ------------------------------------------------------------------------- *)
let x64_triple = new_definition
 `x64_triple (code:x64_dir list) (P:x64_data->bool) (Q:x64_data->bool) <=>
    !prog addrOf exe k d K.
      x64_host prog addrOf exe /\
      x64_segment prog k code /\
      P d /\
      (!t. Q t ==> x64_ev exe K (MK_x64_state t (addrOf (k + LENGTH code)))) ==>
      x64_ev exe K (MK_x64_state d (addrOf k))`;;

let x64_branch_triple = new_definition
 `x64_branch_triple (code:x64_dir list) (target:num list) (taken:bool)
                    (P:x64_data->bool) (Q:x64_data->bool) <=>
    !prog addrOf exe k d K.
      x64_host prog addrOf exe /\
      x64_segment prog k code /\
      P d /\
      (!t. Q t ==>
        x64_ev exe K (MK_x64_state t (if taken then x64_labels exe target
                                      else addrOf (k + LENGTH code)))) ==>
      x64_ev exe K (MK_x64_state d (addrOf k))`;;

let X64_TRIPLE_SKIP = prove
 (`!P. x64_triple [] P P`,
  REWRITE_TAC[x64_triple; LENGTH; ADD_CLAUSES] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_TRIPLE_WEAKEN = prove
 (`!code P P' Q Q'.
     (!d. P' d ==> P d) /\ (!d. Q d ==> Q' d) /\ x64_triple code P Q ==>
     x64_triple code P' Q'`,
  REWRITE_TAC[x64_triple] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `prog:x64_dir list` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `t:x64_data` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_TRIPLE_SEQ = prove
 (`!a b P Q R.
     x64_triple a P Q /\ x64_triple b Q R ==>
     x64_triple (APPEND a b) P R`,
  REWRITE_TAC[x64_triple; LENGTH_APPEND] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) k a` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_LEFT THEN EXISTS_TAC `b:x64_dir list` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) (k + LENGTH (a:x64_dir list)) b` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_RIGHT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  POP_ASSUM (fun hsegb -> POP_ASSUM (fun hsega ->
    MP_TAC (ASSUME `!prog addrOf exe k d K.
      x64_host prog addrOf exe /\ x64_segment prog k a /\ P d /\
      (!t. Q t ==> x64_ev exe K (MK_x64_state t (addrOf (k + LENGTH (a:x64_dir list))))) ==>
      x64_ev exe K (MK_x64_state d (addrOf k))`) THEN
    DISCH_THEN (MP_TAC o SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`;
      `k:num`; `d:x64_data`; `K:x64_state->bool`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        ACCEPT_TAC hsega;
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `t:x64_data` THEN DISCH_TAC THEN
        MP_TAC (ASSUME `!prog addrOf exe k d K.
          x64_host prog addrOf exe /\ x64_segment prog k b /\ Q d /\
          (!t. R t ==> x64_ev exe K (MK_x64_state t (addrOf (k + LENGTH (b:x64_dir list))))) ==>
          x64_ev exe K (MK_x64_state d (addrOf k))`) THEN
        DISCH_THEN (MP_TAC o SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`;
          `k + LENGTH (a:x64_dir list)`; `t:x64_data`; `K:x64_state->bool`]) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            ACCEPT_TAC hsegb;
            FIRST_ASSUM ACCEPT_TAC;
            REWRITE_TAC[GSYM ADD_ASSOC] THEN FIRST_ASSUM ACCEPT_TAC];
          DISCH_THEN ACCEPT_TAC]];
      DISCH_THEN ACCEPT_TAC])));;

let X64_TRIPLE_LABEL = prove
 (`!lbl P. x64_triple [XDirLabel lbl] P P`,
  REWRITE_TAC[x64_triple; LENGTH; ADD_CLAUSES] THEN REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`; `k:num`;
    `lbl:num list`; `[]:x64_dir list`] X64_SEG_LABEL_ZERO) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN (fun h -> REWRITE_TAC[GSYM (CONJUNCT1 h)])] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_BRANCH_WEAKEN = prove
 (`!code target taken P P' Q Q'.
     (!d. P' d ==> P d) /\ (!d. Q d ==> Q' d) /\ x64_branch_triple code target taken P Q ==>
     x64_branch_triple code target taken P' Q'`,
  REWRITE_TAC[x64_branch_triple] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `prog:x64_dir list` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `t:x64_data` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_BRANCH_JUMP = prove
 (`!tgt P. x64_branch_triple [XDirInstr (XJump tgt)] tgt T P P`,
  REWRITE_TAC[x64_branch_triple] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT2 X64_EV_RULES) THEN
  SUBGOAL_THEN `x64_fetch exe (addrOf k) = SOME (XJump tgt, addrOf (SUC k))` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[]:x64_dir list`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 3: Concrete Loop Layout Rules (`X64WhileHoare.v`)                    *)
(* ------------------------------------------------------------------------- *)
let x64_while_code = new_definition
 `x64_while_code cond body fuel head finish =
    APPEND [XDirLabel head]
      (APPEND cond (APPEND body (APPEND fuel [XDirInstr (XJump head); XDirLabel finish])))`;;

let X64_WHILE_HEAD_ADDRESS = prove
 (`!prog addrOf exe k cond body fuel head finish.
     x64_host prog addrOf exe /\
     x64_segment prog k (x64_while_code cond body fuel head finish) ==>
     addrOf (SUC k) = addrOf k /\ x64_labels exe head = addrOf k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_while_code; APPEND] THEN STRIP_TAC THEN
  MATCH_MP_TAC X64_SEG_LABEL_ZERO THEN
  EXISTS_TAC `prog:x64_dir list` THEN
  EXISTS_TAC `APPEND cond (APPEND body (APPEND fuel [XDirInstr (XJump head); XDirLabel finish]))` THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_WHILE_FINISH_ADDRESS = prove
 (`!prog addrOf exe k cond body fuel head finish.
     x64_host prog addrOf exe /\
     x64_segment prog k (x64_while_code cond body fuel head finish) ==>
     x64_labels exe finish = addrOf (k + LENGTH (x64_while_code cond body fuel head finish))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_while_code] THEN
  SUBGOAL_THEN
    `APPEND [XDirLabel head]
       (APPEND cond (APPEND body (APPEND fuel [XDirInstr (XJump head); XDirLabel finish]))) =
     APPEND (APPEND [XDirLabel head]
       (APPEND cond (APPEND body (APPEND fuel [XDirInstr (XJump head)])))) [XDirLabel finish]`
    SUBST1_TAC THENL
   [REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]; ALL_TAC] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC X64_END_LABEL_ADDRESS THEN
  EXISTS_TAC `prog:x64_dir list` THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_WHILE_FALSE = prove
 (`!cond body fuel head finish P Q.
     x64_branch_triple cond finish T P Q ==>
     x64_triple (x64_while_code cond body fuel head finish) P Q`,
  REWRITE_TAC[x64_triple; x64_branch_triple] THEN REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`; `k:num`;
    `cond:x64_dir list`; `body:x64_dir list`; `fuel:x64_dir list`; `head:num list`; `finish:num list`]
    X64_WHILE_HEAD_ADDRESS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN (fun h -> REWRITE_TAC[GSYM (CONJUNCT1 h)])] THEN
  SUBGOAL_THEN `x64_labels exe finish = addrOf (k + LENGTH (x64_while_code cond body fuel head finish))`
    ASSUME_TAC THENL
    [MATCH_MP_TAC X64_WHILE_FINISH_ADDRESS THEN
    EXISTS_TAC `prog:x64_dir list` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) (SUC k) cond` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_LEFT THEN
    EXISTS_TAC `APPEND body (APPEND fuel [XDirInstr (XJump head); XDirLabel finish])` THEN
    MATCH_MP_TAC X64_SEG_TAIL THEN EXISTS_TAC `XDirLabel head` THEN
    MP_TAC (ASSUME `x64_segment prog k (x64_while_code cond body fuel head finish)`) THEN
    REWRITE_TAC[x64_while_code; APPEND]; ALL_TAC] THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`;
    `SUC k`; `d:x64_data`; `K:x64_state->bool`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]];
    DISCH_THEN ACCEPT_TAC]);;

let X64_WHILE_CONDITION_EXIT = prove
 (`!cond body fuel head finish target P Q.
     x64_branch_triple cond target T P Q ==>
     x64_branch_triple (x64_while_code cond body fuel head finish) target T P Q`,
  REWRITE_TAC[x64_branch_triple] THEN REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`; `k:num`;
    `cond:x64_dir list`; `body:x64_dir list`; `fuel:x64_dir list`; `head:num list`; `finish:num list`]
    X64_WHILE_HEAD_ADDRESS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN (fun h -> REWRITE_TAC[GSYM (CONJUNCT1 h)])] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) (SUC k) cond` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_LEFT THEN
    EXISTS_TAC `APPEND body (APPEND fuel [XDirInstr (XJump head); XDirLabel finish])` THEN
    MATCH_MP_TAC X64_SEG_TAIL THEN EXISTS_TAC `XDirLabel head` THEN
    MP_TAC (ASSUME `x64_segment prog k (x64_while_code cond body fuel head finish)`) THEN
    REWRITE_TAC[x64_while_code; APPEND]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `prog:x64_dir list` THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_WHILE_BODY_EXIT = prove
 (`!cond body fuel head finish target P Q R.
     x64_branch_triple cond finish F P Q /\
     x64_branch_triple body target T Q R ==>
     x64_branch_triple (x64_while_code cond body fuel head finish) target T P R`,
  REWRITE_TAC[x64_branch_triple] THEN REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`; `k:num`;
    `cond:x64_dir list`; `body:x64_dir list`; `fuel:x64_dir list`; `head:num list`; `finish:num list`]
    X64_WHILE_HEAD_ADDRESS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN (fun h -> REWRITE_TAC[GSYM (CONJUNCT1 h)])] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) (SUC k) (APPEND cond (APPEND body (APPEND fuel [XDirInstr (XJump head); XDirLabel finish])))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_TAIL THEN EXISTS_TAC `XDirLabel head` THEN
    MP_TAC (ASSUME `x64_segment prog k (x64_while_code cond body fuel head finish)`) THEN
    REWRITE_TAC[x64_while_code; APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) (SUC k) cond` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_LEFT THEN
    EXISTS_TAC `APPEND body (APPEND fuel [XDirInstr (XJump head); XDirLabel finish])` THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) (SUC k + LENGTH (cond:x64_dir list)) body` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_LEFT THEN
    EXISTS_TAC `APPEND fuel [XDirInstr (XJump head); XDirLabel finish]` THEN
    MATCH_MP_TAC X64_SEG_APP_RIGHT THEN
    UNDISCH_TAC `x64_segment prog (SUC k) (APPEND cond (APPEND body (APPEND fuel [XDirInstr (XJump head); XDirLabel finish])))` THEN
    DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC (ASSUME `!prog addrOf exe k d K.
    x64_host prog addrOf exe /\ x64_segment prog k cond /\ P d /\
    (!t. Q t ==> x64_ev exe K (MK_x64_state t (addrOf (k + LENGTH (cond:x64_dir list))))) ==>
    x64_ev exe K (MK_x64_state d (addrOf k))`) THEN
  DISCH_THEN (MP_TAC o SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`;
    `SUC k`; `d:x64_data`; `K:x64_state->bool`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `dc:x64_data` THEN DISCH_TAC THEN
      MP_TAC (ASSUME `!prog addrOf exe k d K.
        x64_host prog addrOf exe /\ x64_segment prog k body /\ Q d /\
        (!t. R t ==> x64_ev exe K (MK_x64_state t (x64_labels exe target))) ==>
        x64_ev exe K (MK_x64_state d (addrOf k))`) THEN
      DISCH_THEN (MP_TAC o SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`;
        `SUC k + LENGTH (cond:x64_dir list)`; `dc:x64_data`; `K:x64_state->bool`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN ACCEPT_TAC]];
    DISCH_THEN ACCEPT_TAC]);;

let X64_WHILE_BODY_BREAK = prove
 (`!cond body fuel head finish P Q R.
     x64_branch_triple cond finish F P Q /\
     x64_branch_triple body finish T Q R ==>
     x64_triple (x64_while_code cond body fuel head finish) P R`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`cond:x64_dir list`; `body:x64_dir list`; `fuel:x64_dir list`;
    `head:num list`; `finish:num list`; `finish:num list`;
    `P:x64_data->bool`; `Q:x64_data->bool`; `R:x64_data->bool`]
    X64_WHILE_BODY_EXIT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[x64_branch_triple; x64_triple] THEN
  DISCH_TAC THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x64_labels exe finish = addrOf (k + LENGTH (x64_while_code cond body fuel head finish))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC X64_WHILE_FINISH_ADDRESS THEN
    EXISTS_TAC `prog:x64_dir list` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`;
    `k:num`; `d:x64_data`; `K:x64_state->bool`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]];
    DISCH_THEN ACCEPT_TAC]);;

let X64_WHILE_FUEL_EXIT = prove
 (`!cond body fuel head finish target P Q R T_post.
     x64_branch_triple cond finish F P Q /\
     x64_triple body Q R /\
     x64_branch_triple fuel target T R T_post ==>
     x64_branch_triple (x64_while_code cond body fuel head finish) target T P T_post`,
  REWRITE_TAC[x64_branch_triple; x64_triple] THEN REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`; `k:num`;
    `cond:x64_dir list`; `body:x64_dir list`; `fuel:x64_dir list`; `head:num list`; `finish:num list`]
    X64_WHILE_HEAD_ADDRESS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN (fun h -> REWRITE_TAC[GSYM (CONJUNCT1 h)])] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) (SUC k) (APPEND cond (APPEND body (APPEND fuel [XDirInstr (XJump head); XDirLabel finish])))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_TAIL THEN EXISTS_TAC `XDirLabel head` THEN
    MP_TAC (ASSUME `x64_segment prog k (x64_while_code cond body fuel head finish)`) THEN
    REWRITE_TAC[x64_while_code; APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) (SUC k) cond` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_LEFT THEN
    EXISTS_TAC `APPEND body (APPEND fuel [XDirInstr (XJump head); XDirLabel finish])` THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) (SUC k + LENGTH (cond:x64_dir list)) (APPEND body (APPEND fuel [XDirInstr (XJump head); XDirLabel finish]))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_RIGHT THEN
    UNDISCH_TAC `x64_segment prog (SUC k) (APPEND cond (APPEND body (APPEND fuel [XDirInstr (XJump head); XDirLabel finish])))` THEN
    DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) (SUC k + LENGTH (cond:x64_dir list)) body` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_LEFT THEN
    EXISTS_TAC `APPEND fuel [XDirInstr (XJump head); XDirLabel finish]` THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) ((SUC k + LENGTH (cond:x64_dir list)) + LENGTH (body:x64_dir list)) fuel` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_LEFT THEN
    EXISTS_TAC `[XDirInstr (XJump head); XDirLabel finish]` THEN
    MATCH_MP_TAC X64_SEG_APP_RIGHT THEN
    UNDISCH_TAC `x64_segment prog (SUC k + LENGTH (cond:x64_dir list)) (APPEND body (APPEND fuel [XDirInstr (XJump head); XDirLabel finish]))` THEN
    DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC (ASSUME `!prog addrOf exe k d K.
    x64_host prog addrOf exe /\ x64_segment prog k cond /\ P d /\
    (!t. Q t ==> x64_ev exe K (MK_x64_state t (addrOf (k + LENGTH (cond:x64_dir list))))) ==>
    x64_ev exe K (MK_x64_state d (addrOf k))`) THEN
  DISCH_THEN (MP_TAC o SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`;
    `SUC k`; `d:x64_data`; `K:x64_state->bool`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `dc:x64_data` THEN DISCH_TAC THEN
      MP_TAC (ASSUME `!prog addrOf exe k d K.
        x64_host prog addrOf exe /\ x64_segment prog k body /\ Q d /\
        (!t. R t ==> x64_ev exe K (MK_x64_state t (addrOf (k + LENGTH (body:x64_dir list))))) ==>
        x64_ev exe K (MK_x64_state d (addrOf k))`) THEN
      DISCH_THEN (MP_TAC o SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`;
        `SUC k + LENGTH (cond:x64_dir list)`; `dc:x64_data`; `K:x64_state->bool`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          X_GEN_TAC `db:x64_data` THEN DISCH_TAC THEN
          MP_TAC (ASSUME `!prog addrOf exe k d K.
            x64_host prog addrOf exe /\ x64_segment prog k fuel /\ R d /\
            (!t. T_post t ==> x64_ev exe K (MK_x64_state t (x64_labels exe target))) ==>
            x64_ev exe K (MK_x64_state d (addrOf k))`) THEN
          DISCH_THEN (MP_TAC o SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`;
            `(SUC k + LENGTH (cond:x64_dir list)) + LENGTH (body:x64_dir list)`; `db:x64_data`; `K:x64_state->bool`]) THEN
          ANTS_TAC THENL
           [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            DISCH_THEN ACCEPT_TAC]];
        DISCH_THEN ACCEPT_TAC]];
    DISCH_THEN ACCEPT_TAC]);;

let X64_WHILE_ITERATION = prove
 (`!prog addrOf exe k cond body fuel head finish P Q R T_post d K.
     x64_host prog addrOf exe /\
     x64_segment prog k (x64_while_code cond body fuel head finish) /\
     x64_branch_triple cond finish F P Q /\
     x64_triple body Q R /\
     x64_triple fuel R T_post /\
     P d /\
     (!t. T_post t ==> x64_ev exe K (MK_x64_state t (addrOf k))) ==>
     x64_ev exe K (MK_x64_state d (addrOf k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_branch_triple; x64_triple] THEN STRIP_TAC THEN
  MP_TAC (SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`; `k:num`;
    `cond:x64_dir list`; `body:x64_dir list`; `fuel:x64_dir list`; `head:num list`; `finish:num list`]
    X64_WHILE_HEAD_ADDRESS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) (SUC k) (APPEND cond (APPEND body (APPEND fuel [XDirInstr (XJump head); XDirLabel finish])))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_TAIL THEN EXISTS_TAC `XDirLabel head` THEN
    MP_TAC (ASSUME `x64_segment prog k (x64_while_code cond body fuel head finish)`) THEN
    REWRITE_TAC[x64_while_code; APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) (SUC k) cond` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_LEFT THEN
    EXISTS_TAC `APPEND body (APPEND fuel [XDirInstr (XJump head); XDirLabel finish])` THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) (SUC k + LENGTH (cond:x64_dir list)) (APPEND body (APPEND fuel [XDirInstr (XJump head); XDirLabel finish]))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_RIGHT THEN
    UNDISCH_TAC `x64_segment prog (SUC k) (APPEND cond (APPEND body (APPEND fuel [XDirInstr (XJump head); XDirLabel finish])))` THEN
    DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) (SUC k + LENGTH (cond:x64_dir list)) body` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_LEFT THEN
    EXISTS_TAC `APPEND fuel [XDirInstr (XJump head); XDirLabel finish]` THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) ((SUC k + LENGTH (cond:x64_dir list)) + LENGTH (body:x64_dir list)) (APPEND fuel [XDirInstr (XJump head); XDirLabel finish])`
    ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_RIGHT THEN
    UNDISCH_TAC `x64_segment prog (SUC k + LENGTH (cond:x64_dir list)) (APPEND body (APPEND fuel [XDirInstr (XJump head); XDirLabel finish]))` THEN
    DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) ((SUC k + LENGTH (cond:x64_dir list)) + LENGTH (body:x64_dir list)) fuel` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_LEFT THEN
    EXISTS_TAC `[XDirInstr (XJump head); XDirLabel finish]` THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_segment (prog:x64_dir list) (((SUC k + LENGTH (cond:x64_dir list)) + LENGTH (body:x64_dir list)) + LENGTH (fuel:x64_dir list)) [XDirInstr (XJump head); XDirLabel finish]`
    ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_APP_RIGHT THEN
    UNDISCH_TAC `x64_segment prog ((SUC k + LENGTH (cond:x64_dir list)) + LENGTH (body:x64_dir list)) (APPEND fuel [XDirInstr (XJump head); XDirLabel finish])` THEN
    DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_fetch exe (addrOf (((SUC k + LENGTH (cond:x64_dir list)) + LENGTH (body:x64_dir list)) + LENGTH (fuel:x64_dir list))) =
                SOME (XJump head, addrOf (SUC (((SUC k + LENGTH (cond:x64_dir list)) + LENGTH (body:x64_dir list)) + LENGTH (fuel:x64_dir list))))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC X64_SEG_INSTR THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `[XDirLabel finish]`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM (ASSUME `addrOf (SUC k) = (addrOf k):word64`)] THEN
  MP_TAC (ASSUME `!prog addrOf exe k d K.
    x64_host prog addrOf exe /\ x64_segment prog k cond /\ P d /\
    (!t. Q t ==> x64_ev exe K (MK_x64_state t (addrOf (k + LENGTH (cond:x64_dir list))))) ==>
    x64_ev exe K (MK_x64_state d (addrOf k))`) THEN
  DISCH_THEN (MP_TAC o SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`;
    `SUC k`; `d:x64_data`; `K:x64_state->bool`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `dc:x64_data` THEN DISCH_TAC THEN
      MP_TAC (ASSUME `!prog addrOf exe k d K.
        x64_host prog addrOf exe /\ x64_segment prog k body /\ Q d /\
        (!t. R t ==> x64_ev exe K (MK_x64_state t (addrOf (k + LENGTH (body:x64_dir list))))) ==>
        x64_ev exe K (MK_x64_state d (addrOf k))`) THEN
      DISCH_THEN (MP_TAC o SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`;
        `SUC k + LENGTH (cond:x64_dir list)`; `dc:x64_data`; `K:x64_state->bool`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          X_GEN_TAC `db:x64_data` THEN DISCH_TAC THEN
          MP_TAC (ASSUME `!prog addrOf exe k d K.
            x64_host prog addrOf exe /\ x64_segment prog k fuel /\ R d /\
            (!t. T_post t ==> x64_ev exe K (MK_x64_state t (addrOf (k + LENGTH (fuel:x64_dir list))))) ==>
            x64_ev exe K (MK_x64_state d (addrOf k))`) THEN
          DISCH_THEN (MP_TAC o SPECL [`prog:x64_dir list`; `addrOf:num->word64`; `exe:x64_exec`;
            `(SUC k + LENGTH (cond:x64_dir list)) + LENGTH (body:x64_dir list)`; `db:x64_data`; `K:x64_state->bool`]) THEN
          ANTS_TAC THENL
           [REPEAT CONJ_TAC THENL
             [FIRST_ASSUM ACCEPT_TAC;
              FIRST_ASSUM ACCEPT_TAC;
              FIRST_ASSUM ACCEPT_TAC;
              X_GEN_TAC `df:x64_data` THEN DISCH_TAC THEN
              MATCH_MP_TAC (CONJUNCT2 X64_EV_RULES) THEN
              ASM_REWRITE_TAC[x64_step_all; x64_pc; x64_machine; x64_interp_all] THEN
              MP_TAC (ASSUME `!t. T_post t ==> x64_ev exe K (MK_x64_state t ((addrOf:num->word64) (k:num)))`) THEN
              DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
            DISCH_THEN ACCEPT_TAC]];
        DISCH_THEN ACCEPT_TAC]];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: Variant-Guided Loop Termination (`X64WhileRecursion.v`)           *)
(* ------------------------------------------------------------------------- *)
let X64_WHILE_LOOP_INDUCT = prove
 (`!cond body fuel head finish Inv variant Q_done.
     x64_branch_triple cond finish T (\d. Inv d /\ variant d = 0) Q_done /\
     (!n. ?Qc Qb.
       x64_branch_triple cond finish F (\d. Inv d /\ variant d = SUC n) Qc /\
       x64_triple body Qc Qb /\
       x64_triple fuel Qb (\d. Inv d /\ variant d = n)) ==>
     !n. x64_triple (x64_while_code cond body fuel head finish)
           (\d. Inv d /\ variant d = n) Q_done`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  INDUCT_TAC THENL
   [MATCH_MP_TAC X64_WHILE_FALSE THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM (MP_TAC o SPEC `n:num`) THEN
    DISCH_THEN (X_CHOOSE_THEN `Qc:x64_data->bool` (X_CHOOSE_THEN `Qb:x64_data->bool` STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[x64_triple] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC X64_WHILE_ITERATION THEN
    MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `cond:x64_dir list`; `body:x64_dir list`;
      `fuel:x64_dir list`; `head:num list`; `finish:num list`;
      `\d:x64_data. Inv d /\ variant d = SUC n`; `Qc:x64_data->bool`;
      `Qb:x64_data->bool`; `\d:x64_data. Inv d /\ (variant:x64_data->num) d = (n:num)`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      BETA_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `t:x64_data` THEN BETA_TAC THEN STRIP_TAC THEN
      MP_TAC (ASSUME `x64_triple (x64_while_code cond body fuel head finish) (\d. Inv d /\ (variant:x64_data->num) d = (n:num)) Q_done`) THEN
      REWRITE_TAC[x64_triple] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      EXISTS_TAC `prog:x64_dir list` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_while_hoare_theorems =
 [ "X64_SEG_APP_LEFT", X64_SEG_APP_LEFT;
   "X64_SEG_APP_RIGHT", X64_SEG_APP_RIGHT;
   "X64_SEG_LABEL_ZERO", X64_SEG_LABEL_ZERO;
   "X64_END_LABEL_ADDRESS", X64_END_LABEL_ADDRESS;
   "X64_TRIPLE_SKIP", X64_TRIPLE_SKIP;
   "X64_TRIPLE_WEAKEN", X64_TRIPLE_WEAKEN;
   "X64_TRIPLE_SEQ", X64_TRIPLE_SEQ;
   "X64_TRIPLE_LABEL", X64_TRIPLE_LABEL;
   "X64_BRANCH_WEAKEN", X64_BRANCH_WEAKEN;
   "X64_BRANCH_JUMP", X64_BRANCH_JUMP;
   "X64_WHILE_HEAD_ADDRESS", X64_WHILE_HEAD_ADDRESS;
   "X64_WHILE_FINISH_ADDRESS", X64_WHILE_FINISH_ADDRESS;
   "X64_WHILE_FALSE", X64_WHILE_FALSE;
   "X64_WHILE_CONDITION_EXIT", X64_WHILE_CONDITION_EXIT;
   "X64_WHILE_BODY_EXIT", X64_WHILE_BODY_EXIT;
   "X64_WHILE_BODY_BREAK", X64_WHILE_BODY_BREAK;
   "X64_WHILE_FUEL_EXIT", X64_WHILE_FUEL_EXIT;
   "X64_WHILE_ITERATION", X64_WHILE_ITERATION;
   "X64_WHILE_LOOP_INDUCT", X64_WHILE_LOOP_INDUCT ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 while Hoare theorem: " ^ name);
      Printf.printf "[X64 WHILE HOARE VERIFIED] %s\n%!" name)
    x64_while_hoare_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_while_hoare";;
