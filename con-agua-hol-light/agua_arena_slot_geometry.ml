(* ========================================================================= *)
(* agua_arena_slot_geometry.ml: Faithful HOL Light port of                   *)
(* `AguaLArenaRelation.v` and `AguaLArenaSlotGeometry.v` over genuine        *)
(* fixed-width `word64`, `handle32`, `l_mem`, and `arena_table`.             *)
(*                                                                           *)
(* Proves empty-store initialization of the two-tier open-addressing         *)
(* refinement relation (`TIER_RELATION_EMPTY`, `STORE_RELATION_EMPTY`) and   *)
(* non-wrapping 64-bit slot geometry, bounds, metadata separation, and       *)
(* value/key address injectivity and disjointness (`SLOT_START_VALUE`,       *)
(* `SLOT_ADDRESS_VALUE`, `SLOT_KEY_ADDRESS_VALUE`, `SLOT_ADDRESSES_INSIDE`,  *)
(* `SLOT_ADDRESSES_NOT_METADATA`, `SLOT_ADDRESS_INJECTIVE`,                  *)
(* `SLOT_KEY_NOT_VALUE`, `SLOT_KEY_ADDRESS_INJECTIVE`).                      *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats.                                                      *)
(* ========================================================================= *)
open X64_words;;
open Agua_l_syntax;;
open Agua_arena_pool;;
open Agua_arena_schema;;
open Agua_arena_slots;;
open Agua_arena_table;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Two-tier arena open-addressing refinement relation                *)
(* (`AguaLArenaRelation.v`)                                                  *)
(* ------------------------------------------------------------------------- *)
let TIER_WORD_LIMIT = new_definition `TIER_WORD_LIMIT = 2305843009213693952`;;

let TIER_GEOM_CONSTS = prove
 (`TIER_WORD_LIMIT < WORD64_MOD /\
   2 < WORD64_MOD /\
   0 < 4611686022722355200 /\
   ~(2 = 0) /\
   U64 (W64 2) = 2`,
  REWRITE_TAC[TIER_WORD_LIMIT; WORD64_MOD; U64_W64] THEN CONV_TAC NUM_REDUCE_CONV);;

let tier_layout = new_definition
 `tier_layout s m t <=>
    LENGTH (l_words m (l_tierA (sch_slot_arr s) t)) < TIER_WORD_LIMIT /\
    8 <= U64 (slot_count (sch_slot_arr s) m t) /\
    U64 (slot_count (sch_slot_arr s) m t) MOD 8 = 0 /\
    2 + U64 (slot_offset (sch_slot_arr s) m t) + 2 * U64 (slot_count (sch_slot_arr s) m t) <=
      LENGTH (l_words m (l_tierA (sch_slot_arr s) t)) /\
    (t = W64 0 ==> slot_offset (sch_slot_arr s) m t = W64 0)`;;

let grow_relation = new_definition
 `grow_relation s m <=> tier_layout s m (W64 0) /\ tier_layout s m (W64 1)`;;

let slots_ok = new_definition
 `slots_ok s hash key_pred m t c <=>
    (!j. U64 j < U64 (slot_count (sch_slot_arr s) m t) ==>
         U64 (slot_value s m t j) <= c) /\
    (!j. U64 j < U64 (slot_count (sch_slot_arr s) m t) /\
         ~(slot_value s m t j = W64 0) ==>
         key_pred m t (w64_sub (slot_value s m t j) (W64 1)) (slot_key s m t j)) /\
    (!i. U64 i < c ==>
         ?d. slot_value s m t
               (probe_walk (slot_count (sch_slot_arr s) m t)
                  (slot_home (hash m t i) (slot_count (sch_slot_arr s) m t)) d) =
               w64_add i (W64 1) /\
             !e. e < d ==>
                 ~(slot_value s m t
                     (probe_walk (slot_count (sch_slot_arr s) m t)
                        (slot_home (hash m t i) (slot_count (sch_slot_arr s) m t)) e) = W64 0))`;;

let tier_relation = new_definition
 `tier_relation s eq r_pred hash key_pred m t (tb:(A,D,handle32) arena_table) <=>
    U64 (sch_count s m t) = LENGTH (arena_tbl_nodes tb) /\
    LENGTH (arena_tbl_nodes tb) <= sch_node_cap s /\
    U64 (sch_width s) * LENGTH (arena_tbl_nodes tb) <=
      LENGTH (l_words m (l_tierA (sch_rec_arr s) t)) /\
    (!i a. l_get_n (arena_tbl_nodes tb) (U64 i) = SOME a ==> r_pred m t i a) /\
    (!i a. l_get_n (arena_tbl_nodes tb) (U64 i) = SOME a ==>
           arena_tbl_find eq tb a = SOME (h32_decode (sch_make_handle s t i))) /\
    (!a x. arena_tbl_find eq tb a = SOME x ==>
           l_get_n (arena_tbl_nodes tb) (h32_index x) = SOME a) /\
    slots_ok s hash key_pred m t (LENGTH (arena_tbl_nodes tb))`;;

let store_relation = new_definition
 `store_relation s eq r_pred hash key_pred m on
                 (persistent:(A,D,handle32) arena_table)
                 (scratch:(A,D,handle32) arena_table) <=>
    (U64 (sch_cnt_adr s) + 2 <= LENGTH (l_words m (l_tier0 1)) /\
     U64 (l_read_word m (l_tier0 1) (W64 62)) < 4611686022722355200) /\
    (~(l_read_word m (l_tier0 1) (W64 1) = W64 0) <=> on) /\
    tier_relation s eq r_pred hash key_pred m (W64 0) persistent /\
    tier_relation s eq r_pred hash key_pred m (W64 1) scratch /\
    grow_relation s m`;;

let TIER_RELATION_EMPTY = prove
 (`!s (eq:A->A->bool) r_pred hash key_pred m t.
     sch_count s m t = W64 0 /\
     (!j. U64 j < U64 (slot_count (sch_slot_arr s) m t) ==> slot_value s m t j = W64 0) ==>
     tier_relation s eq r_pred hash key_pred m t (arena_tbl_empty:(A,D,handle32) arena_table)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tier_relation; arena_tbl_empty; arena_tbl_nodes; arena_tbl_find;
    arena_tbl_entries; arena_tbl_find_entry; LENGTH; l_get_n; distinctness "option";
    MULT_CLAUSES; LE_0; slots_ok] THEN
  ASM_REWRITE_TAC[U64_W64_0; LE_0; LT] THEN
  ASM_MESON_TAC[U64_W64_0; LE_0]);;

let STORE_RELATION_EMPTY = prove
 (`!s (eq:A->A->bool) r_pred hash key_pred m.
     U64 (sch_cnt_adr s) + 2 <= LENGTH (l_words m (l_tier0 1)) /\
     (!x. l_read_word m (l_tier0 1) x = W64 0) /\
     grow_relation s m /\
     (!t j. (t = W64 0 \/ t = W64 1) /\
            U64 j < U64 (slot_count (sch_slot_arr s) m t) ==>
            slot_value s m t j = W64 0) ==>
     store_relation s eq r_pred hash key_pred m F
       (arena_tbl_empty:(A,D,handle32) arena_table)
       (arena_tbl_empty:(A,D,handle32) arena_table)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[store_relation] THEN
  ASM_REWRITE_TAC[U64_W64_0; TIER_GEOM_CONSTS] THEN CONJ_TAC THEN
  MATCH_MP_TAC TIER_RELATION_EMPTY THEN ASM_REWRITE_TAC[sch_count] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: Non-wrapping 64-bit slot geometry, bounds, metadata separation,   *)
(* and injectivity (`AguaLArenaSlotGeometry.v`)                              *)
(* ------------------------------------------------------------------------- *)
let SLOT_START_VALUE = prove
 (`!s m t. tier_layout s m t ==>
           U64 (slot_start (sch_slot_arr s) m t) =
           U64 (slot_offset (sch_slot_arr s) m t) + 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tier_layout; slot_start; w64_add; U64_W64; TIER_GEOM_CONSTS] THEN
  STRIP_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `TIER_WORD_LIMIT` THEN
  REWRITE_TAC[TIER_GEOM_CONSTS] THEN
  MATCH_MP_TAC LET_TRANS THEN
  EXISTS_TAC `LENGTH (l_words m (l_tierA (sch_slot_arr s) t))` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `2 + U64 (slot_offset (sch_slot_arr s) m t) + 2 * U64 (slot_count (sch_slot_arr s) m t)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `2 + U64 (slot_offset (sch_slot_arr s) m t) + 2 * U64 (slot_count (sch_slot_arr s) m t) =
                (U64 (slot_offset (sch_slot_arr s) m t) + 2) + 2 * U64 (slot_count (sch_slot_arr s) m t)`
    SUBST1_TAC THENL [SIMP_TAC[ADD_AC]; REWRITE_TAC[LE_ADD]]);;

let SLOT_2J_LT_LIMIT = prove
 (`!off n j lim.
     j < n /\ 2 + off + 2 * n <= lim ==> off + 3 + 2 * j < lim`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `SUC j <= n` ASSUME_TAC THENL [ASM_REWRITE_TAC[LE_SUC_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `2 * SUC j <= 2 * n` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `2 * SUC j = 2 * j + 2` ASSUME_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES] THEN SIMP_TAC[ADD_AC]; ALL_TAC] THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 + off + 2 * n` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 + off + (2 * j + 2)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `off + 3 + 2 * j = (off + 2 * j) + 3` SUBST1_TAC THENL
     [SIMP_TAC[ADD_AC]; ALL_TAC] THEN
    SUBGOAL_THEN `2 + off + (2 * j + 2) = (off + 2 * j) + (2 + 2)` SUBST1_TAC THENL
     [SIMP_TAC[ADD_AC]; ALL_TAC] THEN
    REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[LE_ADD_LCANCEL] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM (ASSUME `2 * SUC j = 2 * j + 2`)] THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let SLOT_2J_ADD_BOUND = prove
 (`!off n j lim.
     j < n /\ 2 + off + 2 * n <= lim ==>
     off + 2 + 2 * j < lim /\ off + 3 + 2 * j <= lim`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`off:num`; `n:num`; `j:num`; `lim:num`] SLOT_2J_LT_LIMIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `off + 3 + 2 * j` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `off + 2 + 2 * j = (off + 2 * j) + 2` SUBST1_TAC THENL [SIMP_TAC[ADD_AC]; ALL_TAC] THEN
    SUBGOAL_THEN `off + 3 + 2 * j = (off + 2 * j) + 3` SUBST1_TAC THENL [SIMP_TAC[ADD_AC]; ALL_TAC] THEN
    REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC]);;

let SLOT_ADDRESS_VALUE = prove
 (`!s m t j.
     tier_layout s m t /\ U64 j < U64 (slot_count (sch_slot_arr s) m t) ==>
     U64 (slot_address (sch_slot_arr s) m t j) =
     U64 (slot_offset (sch_slot_arr s) m t) + 2 + 2 * U64 j`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`s:arena_schema`; `m:l_mem`; `t:word64`] SLOT_START_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC (REWRITE_RULE[tier_layout] (ASSUME `tier_layout s m t`)) THEN STRIP_TAC THEN
  MP_TAC (SPECL [`U64 (slot_offset (sch_slot_arr s) m t)`;
                 `U64 (slot_count (sch_slot_arr s) m t)`;
                 `U64 j`;
                 `LENGTH (l_words m (l_tierA (sch_slot_arr s) t))`] SLOT_2J_ADD_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `U64 (slot_offset (sch_slot_arr s) m t) + 2 + 2 * U64 j < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `TIER_WORD_LIMIT` THEN
    REWRITE_TAC[TIER_GEOM_CONSTS] THEN MATCH_MP_TAC LT_TRANS THEN
    EXISTS_TAC `LENGTH (l_words m (l_tierA (sch_slot_arr s) t))` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `U64 j * 2 < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `U64 (slot_offset (sch_slot_arr s) m t) + 2 + 2 * U64 j` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `U64 (slot_offset (sch_slot_arr s) m t) + 2 + 2 * U64 j =
                  U64 j * 2 + (U64 (slot_offset (sch_slot_arr s) m t) + 2)` SUBST1_TAC THENL
     [SIMP_TAC[ADD_AC; MULT_AC]; REWRITE_TAC[LE_ADD]]; ALL_TAC] THEN
  REWRITE_TAC[slot_address; w64_add; w64_mul; U64_W64; TIER_GEOM_CONSTS] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  SUBGOAL_THEN `(U64 (slot_offset (sch_slot_arr s) m t) + 2) + U64 j * 2 =
                U64 (slot_offset (sch_slot_arr s) m t) + 2 + 2 * U64 j` SUBST1_TAC THENL
   [SIMP_TAC[ADD_AC; MULT_AC]; ASM_SIMP_TAC[MOD_LT]]);;

let SLOT_KEY_ADDRESS_VALUE = prove
 (`!s m t j.
     tier_layout s m t /\ U64 j < U64 (slot_count (sch_slot_arr s) m t) ==>
     U64 (w64_add (slot_address (sch_slot_arr s) m t j) (W64 1)) =
     U64 (slot_offset (sch_slot_arr s) m t) + 3 + 2 * U64 j`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`s:arena_schema`; `m:l_mem`; `t:word64`; `j:word64`] SLOT_ADDRESS_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC (REWRITE_RULE[tier_layout] (ASSUME `tier_layout s m t`)) THEN STRIP_TAC THEN
  MP_TAC (SPECL [`U64 (slot_offset (sch_slot_arr s) m t)`;
                 `U64 (slot_count (sch_slot_arr s) m t)`;
                 `U64 j`;
                 `LENGTH (l_words m (l_tierA (sch_slot_arr s) t))`] SLOT_2J_LT_LIMIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[w64_add; U64_W64; U64_W64_1] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(U64 (slot_offset (sch_slot_arr s) m t) + 2 + 2 * U64 j) + 1 =
                U64 (slot_offset (sch_slot_arr s) m t) + 3 + 2 * U64 j` SUBST1_TAC THENL
   [SUBGOAL_THEN `(U64 (slot_offset (sch_slot_arr s) m t) + 2 + 2 * U64 j) + 1 =
                  U64 (slot_offset (sch_slot_arr s) m t) + (2 + 1) + 2 * U64 j` SUBST1_TAC THENL
     [SIMP_TAC[ADD_AC]; CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC]; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `TIER_WORD_LIMIT` THEN
  REWRITE_TAC[TIER_GEOM_CONSTS] THEN MATCH_MP_TAC LT_TRANS THEN
  EXISTS_TAC `LENGTH (l_words m (l_tierA (sch_slot_arr s) t))` THEN ASM_REWRITE_TAC[]);;

let SLOT_ADDRESSES_INSIDE = prove
 (`!s m t j.
     tier_layout s m t /\ U64 j < U64 (slot_count (sch_slot_arr s) m t) ==>
     U64 (slot_address (sch_slot_arr s) m t j) <
       LENGTH (l_words m (l_tierA (sch_slot_arr s) t)) /\
     U64 (w64_add (slot_address (sch_slot_arr s) m t j) (W64 1)) <
       LENGTH (l_words m (l_tierA (sch_slot_arr s) t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC (REWRITE_RULE[tier_layout] (ASSUME `tier_layout s m t`)) THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[SLOT_ADDRESS_VALUE] THEN
    MP_TAC (SPECL [`U64 (slot_offset (sch_slot_arr s) m t)`;
                   `U64 (slot_count (sch_slot_arr s) m t)`;
                   `U64 j`;
                   `LENGTH (l_words m (l_tierA (sch_slot_arr s) t))`] SLOT_2J_ADD_BOUND) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_SIMP_TAC[SLOT_KEY_ADDRESS_VALUE] THEN
    MATCH_MP_TAC SLOT_2J_LT_LIMIT THEN
    EXISTS_TAC `U64 (slot_count (sch_slot_arr s) m t)` THEN ASM_REWRITE_TAC[]]);;

let SLOT_ADDRESSES_NOT_METADATA = prove
 (`!s m t j x.
     tier_layout s m t /\ U64 j < U64 (slot_count (sch_slot_arr s) m t) /\ U64 x < 2 ==>
     ~(slot_address (sch_slot_arr s) m t j = x) /\
     ~(w64_add (slot_address (sch_slot_arr s) m t j) (W64 1) = x)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC (AP_TERM `U64` (ASSUME `slot_address (sch_slot_arr s) m t j = x`)) THEN
    ASM_SIMP_TAC[SLOT_ADDRESS_VALUE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `2 <= U64 x` ASSUME_TAC THENL
     [POP_ASSUM (SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `U64 (slot_offset (sch_slot_arr s) m t) + 2 + 2 * U64 j =
                    2 + (U64 (slot_offset (sch_slot_arr s) m t) + 2 * U64 j)` SUBST1_TAC THENL
       [SIMP_TAC[ADD_AC]; REWRITE_TAC[LE_ADD]];
      ASM_MESON_TAC[NOT_LE]];
    MP_TAC (AP_TERM `U64` (ASSUME `w64_add (slot_address (sch_slot_arr s) m t j) (W64 1) = x`)) THEN
    ASM_SIMP_TAC[SLOT_KEY_ADDRESS_VALUE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `2 <= U64 x` ASSUME_TAC THENL
     [POP_ASSUM (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `3` THEN CONJ_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV;
        SUBGOAL_THEN `U64 (slot_offset (sch_slot_arr s) m t) + 3 + 2 * U64 j =
                      3 + (U64 (slot_offset (sch_slot_arr s) m t) + 2 * U64 j)` SUBST1_TAC THENL
         [SIMP_TAC[ADD_AC]; REWRITE_TAC[LE_ADD]]];
      ASM_MESON_TAC[NOT_LE]]]);;

let SLOT_ADDRESS_INJECTIVE = prove
 (`!s m t j k.
     tier_layout s m t /\
     U64 j < U64 (slot_count (sch_slot_arr s) m t) /\
     U64 k < U64 (slot_count (sch_slot_arr s) m t) /\
     slot_address (sch_slot_arr s) m t j = slot_address (sch_slot_arr s) m t k ==>
     j = k`,
  REPEAT STRIP_TAC THEN
  POP_ASSUM (MP_TAC o AP_TERM `U64`) THEN
  MP_TAC (SPECL [`s:arena_schema`; `m:l_mem`; `t:word64`; `j:word64`] SLOT_ADDRESS_VALUE) THEN
  MP_TAC (SPECL [`s:arena_schema`; `m:l_mem`; `t:word64`; `k:word64`] SLOT_ADDRESS_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[EQ_ADD_LCANCEL; EQ_MULT_LCANCEL; TIER_GEOM_CONSTS; GSYM W64_EQ_IFF]);;

let SLOT_KEY_NOT_VALUE = prove
 (`!s m t j k.
     tier_layout s m t /\
     U64 j < U64 (slot_count (sch_slot_arr s) m t) /\
     U64 k < U64 (slot_count (sch_slot_arr s) m t) ==>
     ~(w64_add (slot_address (sch_slot_arr s) m t j) (W64 1) =
       slot_address (sch_slot_arr s) m t k)`,
  REPEAT STRIP_TAC THEN
  POP_ASSUM (MP_TAC o AP_TERM `U64`) THEN
  MP_TAC (SPECL [`s:arena_schema`; `m:l_mem`; `t:word64`; `j:word64`] SLOT_KEY_ADDRESS_VALUE) THEN
  MP_TAC (SPECL [`s:arena_schema`; `m:l_mem`; `t:word64`; `k:word64`] SLOT_ADDRESS_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[EQ_ADD_LCANCEL] THEN
  DISCH_THEN (MP_TAC o AP_TERM `EVEN`) THEN
  REWRITE_TAC[EVEN_ADD; EVEN_MULT] THEN CONV_TAC NUM_REDUCE_CONV);;

let SLOT_KEY_ADDRESS_INJECTIVE = prove
 (`!s m t j k.
     tier_layout s m t /\
     U64 j < U64 (slot_count (sch_slot_arr s) m t) /\
     U64 k < U64 (slot_count (sch_slot_arr s) m t) /\
     w64_add (slot_address (sch_slot_arr s) m t j) (W64 1) =
       w64_add (slot_address (sch_slot_arr s) m t k) (W64 1) ==>
     j = k`,
  REPEAT STRIP_TAC THEN
  POP_ASSUM (MP_TAC o AP_TERM `U64`) THEN
  MP_TAC (SPECL [`s:arena_schema`; `m:l_mem`; `t:word64`; `j:word64`] SLOT_KEY_ADDRESS_VALUE) THEN
  MP_TAC (SPECL [`s:arena_schema`; `m:l_mem`; `t:word64`; `k:word64`] SLOT_KEY_ADDRESS_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[EQ_ADD_LCANCEL; EQ_MULT_LCANCEL; TIER_GEOM_CONSTS; GSYM W64_EQ_IFF]);;

let SLOT_ADDRESS_EQB = prove
 (`!s m t j k.
     tier_layout s m t /\
     U64 j < U64 (slot_count (sch_slot_arr s) m t) /\
     U64 k < U64 (slot_count (sch_slot_arr s) m t) ==>
     (w64_eqb (slot_address (sch_slot_arr s) m t j)
              (slot_address (sch_slot_arr s) m t k) <=> w64_eqb j k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[w64_eqb; GSYM W64_EQ_IFF] THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC SLOT_ADDRESS_INJECTIVE THEN
    EXISTS_TAC `s:arena_schema` THEN EXISTS_TAC `m:l_mem` THEN EXISTS_TAC `t:word64` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let SLOT_KEY_ADDRESS_EQB = prove
 (`!s m t j k.
     tier_layout s m t /\
     U64 j < U64 (slot_count (sch_slot_arr s) m t) /\
     U64 k < U64 (slot_count (sch_slot_arr s) m t) ==>
     (w64_eqb (w64_add (slot_address (sch_slot_arr s) m t j) (W64 1))
              (w64_add (slot_address (sch_slot_arr s) m t k) (W64 1)) <=> w64_eqb j k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[w64_eqb; GSYM W64_EQ_IFF] THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC SLOT_KEY_ADDRESS_INJECTIVE THEN
    EXISTS_TAC `s:arena_schema` THEN EXISTS_TAC `m:l_mem` THEN EXISTS_TAC `t:word64` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let agua_arena_slot_geometry_theorems = [
  "TIER_RELATION_EMPTY", TIER_RELATION_EMPTY;
  "STORE_RELATION_EMPTY", STORE_RELATION_EMPTY;
  "SLOT_START_VALUE", SLOT_START_VALUE;
  "SLOT_ADDRESS_VALUE", SLOT_ADDRESS_VALUE;
  "SLOT_KEY_ADDRESS_VALUE", SLOT_KEY_ADDRESS_VALUE;
  "SLOT_ADDRESSES_INSIDE", SLOT_ADDRESSES_INSIDE;
  "SLOT_ADDRESSES_NOT_METADATA", SLOT_ADDRESSES_NOT_METADATA;
  "SLOT_ADDRESS_INJECTIVE", SLOT_ADDRESS_INJECTIVE;
  "SLOT_KEY_NOT_VALUE", SLOT_KEY_NOT_VALUE;
  "SLOT_KEY_ADDRESS_INJECTIVE", SLOT_KEY_ADDRESS_INJECTIVE;
  "SLOT_ADDRESS_EQB", SLOT_ADDRESS_EQB;
  "SLOT_KEY_ADDRESS_EQB", SLOT_KEY_ADDRESS_EQB;
];;

let () =
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Nonclosed ConAgua slot geometry theorem: " ^ name);
    Printf.printf "[AGUA ARENA SLOT GEOMETRY VERIFIED] %s\n%!" name
  ) agua_arena_slot_geometry_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in agua_arena_slot_geometry";;
