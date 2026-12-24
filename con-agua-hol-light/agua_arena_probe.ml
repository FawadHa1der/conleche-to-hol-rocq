(* ========================================================================= *)
(* agua_arena_probe.ml: Faithful HOL Light port of `AguaLArenaProbe.v`,      *)
(* `AguaLArenaProbeTrace.v`, `AguaLArenaProbeHit.v`, `AguaLArenaProbeMiss.v`,*)
(* and `AguaLArenaProbeOutcome.v` (`ConAgua/Arena/ConsLibSpec*.lean`) over   *)
(* genuine fixed-width `word64` values and `slot_decode` / `probe_walk`.     *)
(*                                                                           *)
(* Proves the non-wrapping probe counter equation, fuel-free unrolling       *)
(* (`PROBE_EQUATION`), free/full base cases, hit soundness (`PROBE_HIT`),    *)
(* miss soundness with exact non-wrapping distance and collision history     *)
(* (`PROBE_MISS`), full outcome trichotomy (`PROBE_OUTCOME`), and slot       *)
(* index bounds (`PROBE_SLOT_BOUNDED`).                                      *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats.                                                      *)
(* ========================================================================= *)
open X64_words;;
open Agua_l_syntax;;
open Agua_arena_slots;;
open X64_elf_call;;

let probe_value = new_definition
 `probe_value sl b r j =
    slot_decode (l_get_d (W64 0) sl (U64 (w64_add r (w64_mul j (W64 2))))) b`;;

let probe_key = new_definition
 `probe_key sl r j =
    l_get_d (W64 0) sl (U64 (w64_add (w64_add r (w64_mul j (W64 2))) (W64 1)))`;;

let probe_match = new_definition
 `probe_match sl mt ex q b r j <=>
    probe_key sl r j = q /\ (ex \/ mt (w64_sub (probe_value sl b r j) (W64 1)))`;;

let probe_fuel = new_recursive_definition num_RECURSION
 `(!sl mt ex q b n r j d.
     probe_fuel 0 sl mt ex q b n r j d = []) /\
  (!k sl mt ex q b n r j d.
     probe_fuel (SUC k) sl mt ex q b n r j d =
       if U64 d < U64 n then
         if probe_value sl b r j = W64 0 then [W64 0; W64 0; j; d]
         else if probe_match sl mt ex q b r j then
           [W64 1; w64_sub (probe_value sl b r j) (W64 1); j; d]
         else
           probe_fuel k sl mt ex q b n r (probe_next n j) (w64_add d (W64 1))
       else [])`;;

let arena_probe = new_definition
 `arena_probe sl mt ex q b n r j d =
    probe_fuel (U64 n - U64 d) sl mt ex q b n r j d`;;

let probe_failed_slot = new_definition
 `probe_failed_slot sl mt ex q b r j <=>
    ~(probe_value sl b r j = W64 0) /\ ~(probe_match sl mt ex q b r j)`;;

let probe_outcome_rel = new_definition
 `probe_outcome_rel sl mt ex q b n r values <=>
    values = [] \/
    ?j d. U64 d < U64 n /\
          ((values = [W64 0; W64 0; j; d] /\ probe_value sl b r j = W64 0) \/
           (values = [W64 1; w64_sub (probe_value sl b r j) (W64 1); j; d] /\
            ~(probe_value sl b r j = W64 0) /\
            probe_key sl r j = q /\
            (ex \/ mt (w64_sub (probe_value sl b r j) (W64 1)))))`;;

(* ------------------------------------------------------------------------- *)
(* Counter non-wrap & unrolling equation (`AguaLArenaProbe.v`)               *)
(* ------------------------------------------------------------------------- *)
let PROBE_COUNTER_NEXT = prove
 (`!n d. U64 d < U64 n ==> U64 (w64_add d (W64 1)) = U64 d + 1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[w64_add; U64_W64; U64_W64_1] THEN
  MATCH_MP_TAC MOD_LT THEN
  SUBGOAL_THEN `U64 d + 1 <= U64 n` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ADD1; LE_SUC_LT] THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `U64 n` THEN ASM_REWRITE_TAC[U64_LT]]);;

let PROBE_BUDGET_NEXT = prove
 (`!n d. U64 d < U64 n ==>
         U64 n - U64 d = SUC (U64 n - U64 (w64_add d (W64 1)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`n:word64`; `d:word64`] PROBE_COUNTER_NEXT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `?k. U64 n = U64 d + SUC k` (X_CHOOSE_THEN `k:num` SUBST1_TAC) THENL
   [MP_TAC (SPECL [`U64 d`; `U64 n`] LT_EXISTS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN EXISTS_TAC `k:num` THEN
    REWRITE_TAC[ADD_CLAUSES];
    SUBGOAL_THEN `(U64 d + SUC k) - U64 d = SUC k` SUBST1_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ADD_SYM] THEN REWRITE_TAC[ADD_SUB];
      SUBGOAL_THEN `(U64 d + SUC k) - (U64 d + 1) = k` SUBST1_TAC THENL
        [SUBGOAL_THEN `U64 d + SUC k = k + (U64 d + 1)` SUBST1_TAC THENL
          [REWRITE_TAC[ONE; ADD_CLAUSES] THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC ADD_SYM;
           REWRITE_TAC[ADD_SUB]];
        REFL_TAC]]]);;

let PROBE_EQUATION = prove
 (`!sl mt ex q b n r j d.
     arena_probe sl mt ex q b n r j d =
       if U64 d < U64 n then
         if probe_value sl b r j = W64 0 then [W64 0; W64 0; j; d]
         else if probe_match sl mt ex q b r j then
           [W64 1; w64_sub (probe_value sl b r j) (W64 1); j; d]
         else
           arena_probe sl mt ex q b n r (probe_next n j) (w64_add d (W64 1))
       else []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arena_probe] THEN
  ASM_CASES_TAC `U64 d < U64 n` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC (SPECL [`n:word64`; `d:word64`] PROBE_BUDGET_NEXT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[probe_fuel];
    SUBGOAL_THEN `U64 n - U64 d = 0` SUBST1_TAC THENL
     [REWRITE_TAC[SUB_EQ_0; GSYM NOT_LT] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[probe_fuel]]]);;

let PROBE_FREE = prove
 (`!sl mt ex q b n r j d.
     U64 d < U64 n /\ probe_value sl b r j = W64 0 ==>
     arena_probe sl mt ex q b n r j d = [W64 0; W64 0; j; d]`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[PROBE_EQUATION] THEN ASM_REWRITE_TAC[]);;

let PROBE_FULL = prove
 (`!sl mt ex q b n r j d.
     U64 n <= U64 d ==> arena_probe sl mt ex q b n r j d = []`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[PROBE_EQUATION] THEN
  ASM_REWRITE_TAC[GSYM NOT_LE]);;

let PROBE_WALK_ADVANCE = prove
 (`!n j e. probe_walk n j (SUC e) = probe_walk n (probe_next n j) e`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[probe_walk];
    ONCE_REWRITE_TAC[probe_walk] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Hit soundness (`AguaLArenaProbeHit.v`)                                    *)
(* ------------------------------------------------------------------------- *)
let PROBE_FUEL_HIT = prove
 (`!fuel sl mt ex q b n r j d i found steps.
     U64 j < U64 n /\
     probe_fuel fuel sl mt ex q b n r j d = [W64 1; i; found; steps] ==>
     U64 found < U64 n /\ U64 steps < U64 n /\
     ~(probe_value sl b r found = W64 0) /\
     w64_sub (probe_value sl b r found) (W64 1) = i /\
     probe_key sl r found = q /\ (ex \/ mt i)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[probe_fuel; distinctness "list"] THEN
  ASM_CASES_TAC `U64 d < U64 n` THEN ASM_REWRITE_TAC[distinctness "list"] THEN
  ASM_CASES_TAC `probe_value sl b r j = W64 0` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[CONS_11; W64_0_NE_1];
    ASM_CASES_TAC `probe_match sl mt ex q b r j` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[CONS_11] THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
          (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)))) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC (REWRITE_RULE[probe_match] (ASSUME `probe_match sl mt ex q b r j`)) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      STRIP_TAC THEN
      FIRST_X_ASSUM (MATCH_MP_TAC o SPECL
        [`sl:word64 list`; `mt:word64->bool`; `ex:bool`; `q:word64`; `b:word64`;
         `n:word64`; `r:word64`; `probe_next n j`; `w64_add d (W64 1)`;
         `i:word64`; `found:word64`; `steps:word64`]) THEN
      ASM_SIMP_TAC[PROBE_NEXT_BOUNDED]]]);;

let PROBE_HIT = prove
 (`!sl mt ex q b n r j d i found steps.
     U64 j < U64 n /\
     arena_probe sl mt ex q b n r j d = [W64 1; i; found; steps] ==>
     U64 found < U64 n /\ U64 steps < U64 n /\
     ~(probe_value sl b r found = W64 0) /\
     w64_sub (probe_value sl b r found) (W64 1) = i /\
     probe_key sl r found = q /\ (ex \/ mt i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arena_probe] THEN MATCH_ACCEPT_TAC PROBE_FUEL_HIT);;

(* ------------------------------------------------------------------------- *)
(* Miss soundness & collision history (`AguaLArenaProbeMiss.v`)              *)
(* ------------------------------------------------------------------------- *)
let PROBE_FUEL_MISS = prove
 (`!fuel sl mt ex q b n r j d found steps.
     probe_fuel fuel sl mt ex q b n r j d = [W64 0; W64 0; found; steps] ==>
     ?dist. found = probe_walk n j dist /\
            U64 steps = U64 d + dist /\
            probe_value sl b r found = W64 0 /\
            !e. e < dist ==> probe_failed_slot sl mt ex q b r (probe_walk n j e)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[probe_fuel; distinctness "list"] THEN
  ASM_CASES_TAC `U64 d < U64 n` THEN ASM_REWRITE_TAC[distinctness "list"] THEN
  ASM_CASES_TAC `probe_value sl b r j = W64 0` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[CONS_11] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
    EXISTS_TAC `0` THEN ASM_REWRITE_TAC[probe_walk; ADD_CLAUSES; LT];
    ASM_CASES_TAC `probe_match sl mt ex q b r j` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[CONS_11] THEN STRIP_TAC THEN MP_TAC W64_0_NE_1 THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`sl:word64 list`; `mt:word64->bool`; `ex:bool`; `q:word64`; `b:word64`;
         `n:word64`; `r:word64`; `probe_next n j`; `w64_add d (W64 1)`;
         `found:word64`; `steps:word64`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN (X_CHOOSE_THEN `dist:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `SUC dist` THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[PROBE_WALK_ADVANCE];
        UNDISCH_TAC `U64 steps = U64 (w64_add d (W64 1)) + dist` THEN
        MP_TAC (SPECL [`n:word64`; `d:word64`] PROBE_COUNTER_NEXT) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[ONE; ADD_CLAUSES];
        FIRST_ASSUM ACCEPT_TAC;
        GEN_TAC THEN
        DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `e':num` SUBST1_TAC) (SPEC `e:num` num_CASES) THENL
         [DISCH_TAC THEN ASM_REWRITE_TAC[probe_walk; probe_failed_slot];
          REWRITE_TAC[LT_SUC; PROBE_WALK_ADVANCE] THEN FIRST_ASSUM MATCH_ACCEPT_TAC]]]]);;

let PROBE_MISS = prove
 (`!sl mt ex q b n r j d found steps.
     arena_probe sl mt ex q b n r j d = [W64 0; W64 0; found; steps] ==>
     ?dist. found = probe_walk n j dist /\
            U64 steps = U64 d + dist /\
            probe_value sl b r found = W64 0 /\
            !e. e < dist ==> probe_failed_slot sl mt ex q b r (probe_walk n j e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arena_probe] THEN MATCH_ACCEPT_TAC PROBE_FUEL_MISS);;

(* ------------------------------------------------------------------------- *)
(* Outcome trichotomy & slot bounds (`AguaLArenaProbeOutcome.v`)             *)
(* ------------------------------------------------------------------------- *)
let PROBE_FUEL_OUTCOME = prove
 (`!fuel sl mt ex q b n r j d.
     probe_outcome_rel sl mt ex q b n r (probe_fuel fuel sl mt ex q b n r j d)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[probe_fuel] THENL
   [REWRITE_TAC[probe_outcome_rel];
    ASM_CASES_TAC `U64 d < U64 n` THEN ASM_REWRITE_TAC[] THENL
     [ASM_CASES_TAC `probe_value sl b r j = W64 0` THEN ASM_REWRITE_TAC[] THENL
       [REWRITE_TAC[probe_outcome_rel] THEN DISJ2_TAC THEN
        EXISTS_TAC `j:word64` THEN EXISTS_TAC `d:word64` THEN ASM_REWRITE_TAC[];
        ASM_CASES_TAC `probe_match sl mt ex q b r j` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[probe_outcome_rel] THEN DISJ2_TAC THEN
        EXISTS_TAC `j:word64` THEN EXISTS_TAC `d:word64` THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC (REWRITE_RULE[probe_match] (ASSUME `probe_match sl mt ex q b r j`)) THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[probe_outcome_rel]]]);;

let PROBE_OUTCOME = prove
 (`!sl mt ex q b n r j d.
     probe_outcome_rel sl mt ex q b n r (arena_probe sl mt ex q b n r j d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arena_probe; PROBE_FUEL_OUTCOME]);;

let PROBE_FUEL_SLOT_BOUNDED = prove
 (`!fuel sl mt ex q b n r j d.
     U64 j < U64 n ==>
     probe_fuel fuel sl mt ex q b n r j d = [] \/
     ?found i j' d'.
       probe_fuel fuel sl mt ex q b n r j d = [found; i; j'; d'] /\
       U64 j' < U64 n /\ U64 d' < U64 n`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[probe_fuel] THEN DISCH_TAC THEN
  ASM_CASES_TAC `U64 d < U64 n` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `probe_value sl b r j = W64 0` THEN ASM_REWRITE_TAC[] THENL
   [DISJ2_TAC THEN EXISTS_TAC `W64 0` THEN EXISTS_TAC `W64 0` THEN
    EXISTS_TAC `j:word64` THEN EXISTS_TAC `d:word64` THEN ASM_REWRITE_TAC[];
    ASM_CASES_TAC `probe_match sl mt ex q b r j` THEN ASM_REWRITE_TAC[] THENL
     [DISJ2_TAC THEN EXISTS_TAC `W64 1` THEN
      EXISTS_TAC `w64_sub (probe_value sl b r j) (W64 1)` THEN
      EXISTS_TAC `j:word64` THEN EXISTS_TAC `d:word64` THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC PROBE_NEXT_BOUNDED THEN
      FIRST_ASSUM ACCEPT_TAC]]);;

let PROBE_SLOT_BOUNDED = prove
 (`!sl mt ex q b n r j d.
     U64 j < U64 n ==>
     arena_probe sl mt ex q b n r j d = [] \/
     ?found i j' d'.
       arena_probe sl mt ex q b n r j d = [found; i; j'; d'] /\
       U64 j' < U64 n /\ U64 d' < U64 n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arena_probe] THEN MATCH_ACCEPT_TAC PROBE_FUEL_SLOT_BOUNDED);;

let agua_arena_probe_theorems = [
  "PROBE_COUNTER_NEXT", PROBE_COUNTER_NEXT;
  "PROBE_BUDGET_NEXT", PROBE_BUDGET_NEXT;
  "PROBE_EQUATION", PROBE_EQUATION;
  "PROBE_FREE", PROBE_FREE;
  "PROBE_FULL", PROBE_FULL;
  "PROBE_WALK_ADVANCE", PROBE_WALK_ADVANCE;
  "PROBE_HIT", PROBE_HIT;
  "PROBE_MISS", PROBE_MISS;
  "PROBE_OUTCOME", PROBE_OUTCOME;
  "PROBE_SLOT_BOUNDED", PROBE_SLOT_BOUNDED;
];;

let () =
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Nonclosed ConAgua arena probe theorem: " ^ name);
    Printf.printf "[AGUA ARENA PROBE VERIFIED] %s\n%!" name
  ) agua_arena_probe_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in agua_arena_probe";;
