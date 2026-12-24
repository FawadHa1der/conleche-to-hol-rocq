(* ========================================================================= *)
(* agua_arena_slots.ml: Faithful HOL Light port of `AguaLArenaSlots.v`       *)
(* (`ConAgua/Arena/SlotGrow*.lean`): exact arena slot layout, generation     *)
(* base decoding, Lemire fast-range `BMulHi` hash home, and linear probing   *)
(* bounds over genuine fixed-width `word64` and `l_mem`.                     *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel (`arith.ml` +   *)
(* `calc_num.ml`), zero extra axioms, zero cheats.                           *)
(* ========================================================================= *)
open X64_words;;
open X64_compiler_bin;;
open Agua_l_syntax;;
open Agua_arena_pool;;
open Agua_arena_schema;;

let slot_count = new_definition
 `slot_count sa m t = w64_add (l_read_word m (l_tierA sa t) (W64 0)) (W64 8)`;;

let slot_offset = new_definition
 `slot_offset sa m t = l_read_word m (l_tierA sa t) (W64 1)`;;

let slot_start = new_definition
 `slot_start sa m t = w64_add (slot_offset sa m t) (W64 2)`;;

let slot_base = new_definition
 `slot_base m t = w64_mul (l_read_word m (l_tier0 1) (W64 62)) t`;;

let slot_decode = new_definition
 `slot_decode v base = if U64 v <= U64 base then W64 0 else w64_sub v base`;;

let slot_address = new_definition
 `slot_address sa m t j = w64_add (slot_start sa m t) (w64_mul j (W64 2))`;;

let slot_value = new_definition
 `slot_value s m t j =
    slot_decode
      (l_read_word m (l_tierA (sch_slot_arr s) t) (slot_address (sch_slot_arr s) m t j))
      (slot_base m t)`;;

let slot_key = new_definition
 `slot_key s m t j =
    l_read_word m (l_tierA (sch_slot_arr s) t)
      (w64_add (slot_address (sch_slot_arr s) m t j) (W64 1))`;;

let SLOT_GOLDEN = new_definition `SLOT_GOLDEN = W64 11400714819323198485`;;

let slot_home = new_definition
 `slot_home h n =
    let mixed = eval_l_bin BXor (w64_mul h SLOT_GOLDEN) (eval_l_bin BShr (w64_mul h SLOT_GOLDEN) (W64 32)) in
    eval_l_bin BMulHi mixed n`;;

let probe_next = new_definition
 `probe_next n x =
    let next = w64_add x (W64 1) in
    w64_mul next (if U64 next < U64 n then W64 1 else W64 0)`;;

let probe_walk = new_recursive_definition num_RECURSION
 `(!n x. probe_walk n x 0 = x) /\
  (!n x k. probe_walk n x (SUC k) = probe_next n (probe_walk n x k))`;;

let U64_W64_0 = prove
 (`U64 (W64 0) = 0`,
  REWRITE_TAC[U64_W64; MOD_0]);;

let U64_W64_1 = prove
 (`U64 (W64 1) = 1`,
  REWRITE_TAC[U64_W64; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let SLOT_DECODE_ZERO = prove
 (`!base. slot_decode (W64 0) base = W64 0`,
  GEN_TAC THEN REWRITE_TAC[slot_decode; U64_W64_0; LE_0]);;

let MUL_DIV_LT_OF_LT = prove
 (`!a b d. a < d /\ 0 < b ==> (a * b) DIV d < b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LT_NZ] THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `a:num` THEN
    ASM_REWRITE_TAC[LE_0]; ALL_TAC] THEN
  MP_TAC (SPECL [`a * b`; `d:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a * b) DIV d * d < b * d` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `a * b` THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [ASSUME `a * b = (a * b) DIV d * d + (a * b) MOD d`] THEN
      REWRITE_TAC[LE_ADD];
      SUBGOAL_THEN `b * d = d * b` SUBST1_TAC THENL [SIMP_TAC[MULT_AC]; ALL_TAC] THEN
      REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_REWRITE_TAC[GSYM LT_NZ]];
    POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[LT_MULT_RCANCEL]]);;

let W64_MULHI_LT = prove
 (`!a b. 0 < U64 b ==> U64 (w64_mulhi a b) < U64 b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[w64_mulhi; U64_W64] THEN
  SUBGOAL_THEN `(U64 a * U64 b) DIV WORD64_MOD < U64 b` ASSUME_TAC THENL
   [MATCH_MP_TAC MUL_DIV_LT_OF_LT THEN ASM_REWRITE_TAC[U64_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `(U64 a * U64 b) DIV WORD64_MOD < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `U64 b` THEN ASM_REWRITE_TAC[U64_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let HOME_BOUNDED = prove
 (`!h n. 0 < U64 n ==> U64 (slot_home h n) < U64 n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[slot_home] THEN
  CONV_TAC (LAND_CONV (RAND_CONV let_CONV)) THEN
  REWRITE_TAC[eval_l_bin] THEN
  MATCH_MP_TAC W64_MULHI_LT THEN ASM_REWRITE_TAC[]);;

let PROBE_NEXT_BOUNDED = prove
 (`!n x. U64 x < U64 n ==> U64 (probe_next n x) < U64 n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[probe_next] THEN
  CONV_TAC (LAND_CONV (RAND_CONV let_CONV)) THEN
  COND_CASES_TAC THEN REWRITE_TAC[w64_mul; U64_W64; U64_W64_1; U64_W64_0; MULT_CLAUSES; MOD_0] THENL
   [SIMP_TAC[MOD_LT; U64_LT] THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `U64 x` THEN ASM_REWRITE_TAC[LE_0]]);;

let WALK_BOUNDED = prove
 (`!n x steps. U64 x < U64 n ==> U64 (probe_walk n x steps) < U64 n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[probe_walk] THEN
  DISCH_TAC THEN MATCH_MP_TAC PROBE_NEXT_BOUNDED THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let SLOT_DECODE_ACTIVE = prove
 (`!v base. U64 base < U64 v ==>
            U64 (slot_decode v base) = U64 v - U64 base /\ 0 < U64 (slot_decode v base)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(U64 v <= U64 base)` (fun h -> REWRITE_TAC[slot_decode; h]) THENL
   [ASM_REWRITE_TAC[NOT_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `U64 (w64_sub v base) = U64 v - U64 base` ASSUME_TAC THENL
   [REWRITE_TAC[w64_sub; U64_W64] THEN
    MP_TAC (REWRITE_RULE[LT_EXISTS] (ASSUME `U64 base < U64 v`)) THEN
    DISCH_THEN (X_CHOOSE_THEN `d:num` (fun hd ->
      SUBGOAL_THEN `U64 v - U64 base = SUC d` SUBST1_TAC THENL
       [REWRITE_TAC[hd; ADD_SUB2]; ALL_TAC] THEN
      SUBGOAL_THEN `U64 v + (WORD64_MOD - U64 base) = WORD64_MOD + SUC d` SUBST1_TAC THENL
       [MP_TAC (REWRITE_RULE[LT_EXISTS] (SPEC `base:word64` U64_LT)) THEN
        DISCH_THEN (X_CHOOSE_THEN `r:num` (fun hr ->
          REWRITE_TAC[hr; hd; ADD_SUB2] THEN
          SIMP_TAC[ADD_AC]));
        ALL_TAC] THEN
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN CONJ_TAC THENL
       [REWRITE_TAC[MULT_CLAUSES];
        MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `U64 v` THEN
        REWRITE_TAC[U64_LT; hd; LE_ADDR]]));
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC (REWRITE_RULE[LT_EXISTS] (ASSUME `U64 base < U64 v`)) THEN
  DISCH_THEN (X_CHOOSE_THEN `d:num` (fun hd -> REWRITE_TAC[hd; ADD_SUB2; LT_0])));;

let agua_arena_slots_theorems = [
  "SLOT_DECODE_ZERO", SLOT_DECODE_ZERO;
  "MUL_DIV_LT_OF_LT", MUL_DIV_LT_OF_LT;
  "W64_MULHI_LT", W64_MULHI_LT;
  "HOME_BOUNDED", HOME_BOUNDED;
  "PROBE_NEXT_BOUNDED", PROBE_NEXT_BOUNDED;
  "WALK_BOUNDED", WALK_BOUNDED;
  "SLOT_DECODE_ACTIVE", SLOT_DECODE_ACTIVE];;

let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Nonclosed agua_arena_slots theorem: " ^ name);
    Printf.printf "[AGUA ARENA SLOTS VERIFIED] %s\n%!" name)
    agua_arena_slots_theorems;;
