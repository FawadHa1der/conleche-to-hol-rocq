(* ========================================================================= *)
(* agua_l_abi_layout.ml: Faithful HOL Light port of the full ConAgua ABI     *)
(* physical-layout and memory-separation stack:                              *)
(*   - `AguaLTable.v` & `AguaLTableFacts.v` (`l_tier1`, `l_array_code`,      *)
(*     `L_ARRAY_CODE_INJ`, `abi_desc_table`, `dt_layout_ok`, `dt_dom64`,     *)
(*     `dt_pos64`, `dt_min64`, `dt_tbl64`, `DT_FIND_CODE`, `DT_POS64_BOUNDS`,*)
(*     `DT_WAT_POS64`, `DT_DOM64_WAT`, `DT_ADJACENT`).                       *)
(*   - `AguaLPhysicalLayout.v` (`phys_layout`, `pl_desc_end`,                *)
(*     `pl_result_start`, `pl_global_start`, `pl_table_end`, `pl_in_table`,  *)
(*     `pl_in_stack`, `pl_in_array`, `pl_in_byte_array`, `pl_in_word_array`, *)
(*     `pl_in_arrays`, `pl_layout_ok`, `PL_BYTE_WIDTH`, `PL_WORD_WIDTH`,     *)
(*     `PL_BYTE_ARRAY_IFF`, `PL_WORD_ARRAY_IFF`).                            *)
(*   - `AguaLAbiLayout.v` & `AguaLAbiGeometry.v` (pinned constants           *)
(*     `ABI_SLOT = 2^35`, `ABI_STACK = 2^30`, `ABI_WORDS = 2^32`,            *)
(*     `ABI_HALF_SLOT = 2^31`, `ABI_FUEL = 2^62 - 1`, `abi_layout`,          *)
(*     `abi_geom`, `abi_in_slot`, `ABI_SLOT_UNIQUE`, `ABI_SLOT_BELOW`,       *)
(*     `ABI_SLOT_ABOVE`, `ABI_MIN64_BOUND`, `ABI_SIZE_BOUND`,                *)
(*     `ABI_SIZE_MINIMUM`).                                                  *)
(*   - `AguaLAbiRelative.v` (`ABI_TABLE_RELATIVE_IDENTITY`,                  *)
(*     `ABI_CHECKED_RELATIVE`, `ABI_RELATIVE_UNIQUE`,                        *)
(*     `ABI_SLOTS_AT_LEAST_TWO`).                                            *)
(*   - `AguaLAbiArraySlots.v` & `AguaLAbiSeparation.v`                       *)
(*     (`ABI_RELATIVE_POSITION_LAST`, `ABI_ORDINARY_POSITION_SLOT`,          *)
(*     `ABI_TABLE_FRAGMENT_SLOT`, `ABI_WORD_LOCATIONS`, `ABI_WORD_REGION`,   *)
(*     `ABI_WORD_DISJOINT`, `ABI_ARRAY_LOCATIONS`, `ABI_ARRAYS_DISJOINT`).   *)
(*   - `AguaLAbiArrayBounds.v` & `AguaLAbiLayoutOk.v`                        *)
(*     (`ABI_WORD_ENDPOINT`, `ABI_ARRAY_ENDPOINT`, `ABI_TABLE_SIZE`,         *)
(*     `ABI_STACK_ARRAY_DISJOINT`, `ABI_TABLE_ARRAY_DISJOINT`,               *)
(*     capstone `ABI_LAYOUT_CORRECT`:                                        *)
(*       `dt_layout_ok t /\ abi_tab_ok t /\ abi_geom ... ==>                 *)
(*        pl_layout_ok (abi_layout ...)`).                                   *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats, zero MESON.                                          *)
(* ========================================================================= *)
open X64_words;;
open Agua_l_syntax;;

(* ------------------------------------------------------------------------- *)
(* Small Peano arithmetic helpers (hol_fast stops at lists.ml, no ARITH_TAC) *)
(* ------------------------------------------------------------------------- *)
let ABI_MUL_STEP_LE = prove
 (`!s j k. j < k ==> s * j + s <= s * k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s * j + s = s * SUC j` SUBST1_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; ADD_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `SUC j <= k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LE_SUC_LT]; ALL_TAC] THEN
  MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[LE_REFL]);;

let ABI_NAT_CASE_012 = prove
 (`!p. p = 0 \/ p = 1 \/ 2 <= p`,
  GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `p1:num` SUBST1_TAC) (SPEC `p:num` num_CASES) THENL
   [DISJ1_TAC THEN REFL_TAC;
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `p2:num` SUBST1_TAC) (SPEC `p1:num` num_CASES) THENL
     [DISJ2_TAC THEN DISJ1_TAC THEN CONV_TAC NUM_REDUCE_CONV;
      DISJ2_TAC THEN DISJ2_TAC THEN
      SUBGOAL_THEN `2 = SUC (SUC 0)` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      REWRITE_TAC[LE_SUC; LE_0]]]);;

let ABI_LT_SUB1_NEQ = prove
 (`!a b. 1 <= b /\ a < b /\ ~(a = b - 1) ==> a < b - 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `SUC a <= b` ASSUME_TAC THENL [ASM_REWRITE_TAC[LE_SUC_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `(b - 1) + 1 = b` ASSUME_TAC THENL
   [MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `SUC a <= SUC (b - 1)` ASSUME_TAC THENL
   [SUBGOAL_THEN `SUC (b - 1) = b` SUBST1_TAC THENL
     [REWRITE_TAC[ADD1] THEN FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `a <= b - 1` ASSUME_TAC THENL
   [MP_TAC (ASSUME `SUC a <= SUC (b - 1)`) THEN REWRITE_TAC[LE_SUC]; ALL_TAC] THEN
  MP_TAC (ASSUME `a <= b - 1`) THEN REWRITE_TAC[LE_LT] THEN
  DISCH_THEN (DISJ_CASES_THEN2 ACCEPT_TAC ASSUME_TAC) THEN
  UNDISCH_TAC `~(a = b - 1)` THEN ASM_REWRITE_TAC[]);;

let ABI_NAT_TRICHOTOMY = prove
 (`!j k:num. j < k \/ k < j \/ j = k`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 MP_TAC MP_TAC (SPECL [`j:num`; `k:num`] LE_CASES) THEN
  REWRITE_TAC[LE_LT] THENL
   [DISCH_THEN (DISJ_CASES_THEN2
      (fun h -> DISJ1_TAC THEN ACCEPT_TAC h)
      (fun h -> DISJ2_TAC THEN DISJ2_TAC THEN ACCEPT_TAC h));
    DISCH_THEN (DISJ_CASES_THEN2
      (fun h -> DISJ2_TAC THEN DISJ1_TAC THEN ACCEPT_TAC h)
      (fun h -> DISJ2_TAC THEN DISJ2_TAC THEN CONV_TAC SYM_CONV THEN ACCEPT_TAC h))]);;

let ABI_DISJOINT_LT_LE = prove
 (`!a b x:num. x < a /\ a <= b /\ b <= x ==> F`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x < x` MP_TAC THENL
   [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `b:num` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `a:num` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[LT_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Part 1: `AguaLTable.v` & `AguaLTableFacts.v`                              *)
(* ------------------------------------------------------------------------- *)
let l_tier1 = new_definition `l_tier1 a = MK_tiered a T`;;

let l_array_code = new_definition
 `l_array_code (a:l_tiered) = 2 * tier_arr a + (if tier_hi a then 1 else 0)`;;

let L_ARRAY_CODE_INJ = prove
 (`!a b. l_array_code a = l_array_code b ==> a = b`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC (ISPEC `a:l_tiered` (cases "l_tiered")) THEN
  STRUCT_CASES_TAC (ISPEC `b:l_tiered` (cases "l_tiered")) THEN
  REWRITE_TAC[l_array_code; tier_arr; tier_hi; injectivity "l_tiered"] THEN
  BOOL_CASES_TAC `a1:bool` THEN BOOL_CASES_TAC `a1':bool` THEN
  REWRITE_TAC[ADD_CLAUSES; EQ_ADD_RCANCEL] THENL
   [REWRITE_TAC[EQ_MULT_LCANCEL] THEN
    SUBGOAL_THEN `~(2 = 0)` ASSUME_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[]];
    DISCH_TAC THEN
    SUBGOAL_THEN `(2 * a0 + 1) MOD 2 = (2 * a0') MOD 2` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(2 = 0)` ASSUME_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `1 < 2` ASSUME_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_MULT_ADD; MOD_MULT; MOD_LT] THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_TAC THEN
    SUBGOAL_THEN `(2 * a0) MOD 2 = (2 * a0' + 1) MOD 2` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(2 = 0)` ASSUME_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `1 < 2` ASSUME_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_MULT_ADD; MOD_MULT; MOD_LT] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[EQ_MULT_LCANCEL] THEN
    SUBGOAL_THEN `~(2 = 0)` ASSUME_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[]]]);;

let l_array_at_d = new_recursive_definition num_RECURSION
 `(!xs. l_array_at_d 0 xs =
     match xs with
     | [] -> l_tier0 0
     | CONS h t -> h) /\
  (!n xs. l_array_at_d (SUC n) xs =
     match xs with
     | [] -> l_tier0 0
     | CONS h t -> l_array_at_d n t)`;;

let dt_lookup_min = new_recursive_definition list_RECURSION
 `(!key:num. dt_lookup_min key [] = 0) /\
  (!key:num (kv:num#num) rest. dt_lookup_min key (CONS kv rest) =
     if key = FST kv then SND kv else dt_lookup_min key rest)`;;

(* Descriptor table: nb, nw, arrAt, lmap, romWords, nxres, ng, mins, tbl *)
let abi_desc_table_INDUCT, abi_desc_table_RECURSION = define_type
  "abi_desc_table = MK_abi_desc_table num num (l_tiered list) (num -> num option) num num num ((num#num) list) ((num#num) option)";;

let dt_nb        = new_recursive_definition abi_desc_table_RECURSION `dt_nb        (MK_abi_desc_table nb nw arr lm rw nx ng ms tb) = nb`;;
let dt_nw        = new_recursive_definition abi_desc_table_RECURSION `dt_nw        (MK_abi_desc_table nb nw arr lm rw nx ng ms tb) = nw`;;
let dt_arr_at    = new_recursive_definition abi_desc_table_RECURSION `dt_arr_at    (MK_abi_desc_table nb nw arr lm rw nx ng ms tb) = arr`;;
let dt_lmap      = new_recursive_definition abi_desc_table_RECURSION `dt_lmap      (MK_abi_desc_table nb nw arr lm rw nx ng ms tb) = lm`;;
let dt_rom_words = new_recursive_definition abi_desc_table_RECURSION `dt_rom_words (MK_abi_desc_table nb nw arr lm rw nx ng ms tb) = rw`;;
let dt_nxres     = new_recursive_definition abi_desc_table_RECURSION `dt_nxres     (MK_abi_desc_table nb nw arr lm rw nx ng ms tb) = nx`;;
let dt_ng        = new_recursive_definition abi_desc_table_RECURSION `dt_ng        (MK_abi_desc_table nb nw arr lm rw nx ng ms tb) = ng`;;
let dt_mins      = new_recursive_definition abi_desc_table_RECURSION `dt_mins      (MK_abi_desc_table nb nw arr lm rw nx ng ms tb) = ms`;;
let dt_tbl       = new_recursive_definition abi_desc_table_RECURSION `dt_tbl       (MK_abi_desc_table nb nw arr lm rw nx ng ms tb) = tb`;;

let dt_w_at = new_definition `dt_w_at t i = l_array_at_d i (dt_arr_at t)`;;
let dt_width = new_definition `dt_width t p = if p < dt_nb t then 1 else 8`;;

let dt_dom64 = new_definition
 `dt_dom64 t a <=>
    match dt_lmap t (l_array_code a) with
    | SOME p -> dt_nb t <= p
    | NONE -> F`;;

let dt_pos64 = new_definition
 `dt_pos64 t a =
    match dt_lmap t (l_array_code a) with
    | SOME p -> p
    | NONE -> 0`;;

let dt_min64 = new_definition
 `dt_min64 t a = dt_lookup_min (l_array_code a) (dt_mins t)`;;

let dt_tbl64 = new_definition
 `dt_tbl64 t a =
    match dt_tbl t with
    | SOME p -> if ~(tier_hi a) /\ tier_arr a = FST p then SOME (SND p) else NONE
    | NONE -> NONE`;;

(* Checked descriptor-table layout invariant (`AguaLTable.layout_check_parts`) *)
let dt_layout_ok = new_definition
 `dt_layout_ok t <=>
    LENGTH (dt_arr_at t) = dt_nb t + dt_nw t /\
    (!key pos. dt_lmap t key = SOME pos ==>
       pos < dt_nb t + dt_nw t /\ l_array_code (dt_w_at t pos) = key) /\
    (!i. i < dt_nb t + dt_nw t ==> dt_lmap t (l_array_code (dt_w_at t i)) = SOME i) /\
    (!i. i < dt_nb t ==> ~(tier_hi (dt_w_at t i))) /\
    (!i. i < dt_nb t + dt_nw t /\ tier_hi (dt_w_at t i) ==>
       dt_nb t < i /\ dt_w_at t (i - 1) = l_tier0 (tier_arr (dt_w_at t i)))`;;

let DT_FIND_CODE = prove
 (`!t a p. dt_layout_ok t /\ dt_lmap t (l_array_code a) = SOME p ==>
     p < dt_nb t + dt_nw t /\ dt_w_at t p = a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dt_layout_ok] THEN
  DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `p < dt_nb t + dt_nw t /\ l_array_code (dt_w_at t p) = l_array_code a`
    STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM (fun h -> MATCH_MP_TAC h THEN FIRST_ASSUM ACCEPT_TAC) ORELSE
    (UNDISCH_TAC `!key pos. dt_lmap t key = SOME pos ==>
         pos < dt_nb t + dt_nw t /\ l_array_code (dt_w_at t pos) = key` THEN
     DISCH_THEN (MP_TAC o SPECL [`l_array_code a`; `p:num`]) THEN
     ASM_REWRITE_TAC[]);
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC L_ARRAY_CODE_INJ THEN FIRST_ASSUM ACCEPT_TAC]]);;

let DT_POS64_BOUNDS = prove
 (`!t a. dt_layout_ok t /\ dt_dom64 t a ==>
     dt_nb t <= dt_pos64 t a /\ dt_pos64 t a < dt_nb t + dt_nw t /\
     dt_w_at t (dt_pos64 t a) = a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dt_dom64; dt_pos64] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `p:num` ASSUME_TAC)
    (ISPEC `dt_lmap t (l_array_code a)` (cases "option")) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `p < dt_nb t + dt_nw t /\ dt_w_at t p = a` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC DT_FIND_CODE THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let DT_DOM64_WAT = prove
 (`!t p. dt_layout_ok t /\ dt_nb t <= p /\ p < dt_nb t + dt_nw t ==>
     dt_dom64 t (dt_w_at t p) /\ dt_pos64 t (dt_w_at t p) = p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dt_layout_ok; dt_dom64; dt_pos64] THEN
  DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `dt_lmap t (l_array_code (dt_w_at t p)) = SOME p` SUBST1_TAC THENL
   [UNDISCH_TAC `!i. i < dt_nb t + dt_nw t ==> dt_lmap t (l_array_code (dt_w_at t i)) = SOME i` THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[]]);;

let DT_ADJACENT = prove
 (`!t a. dt_layout_ok t /\ dt_dom64 t (l_tier1 a) ==>
     dt_dom64 t (l_tier0 a) /\ dt_pos64 t (l_tier1 a) = dt_pos64 t (l_tier0 a) + 1`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC (SPECL [`t:abi_desc_table`; `l_tier1 a`] DT_POS64_BOUNDS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN STRIP_ASSUME_TAC] THEN
  SUBGOAL_THEN `dt_nb t < dt_pos64 t (l_tier1 a) /\
                dt_w_at t (dt_pos64 t (l_tier1 a) - 1) =
                  l_tier0 (tier_arr (dt_w_at t (dt_pos64 t (l_tier1 a))))`
    STRIP_ASSUME_TAC THENL
   [MP_TAC (ASSUME `dt_layout_ok t`) THEN REWRITE_TAC[dt_layout_ok] THEN
    DISCH_THEN (fun h -> MATCH_MP_TAC (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 h))))) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[l_tier1; tier_hi]; ALL_TAC] THEN
  SUBGOAL_THEN `dt_w_at t (dt_pos64 t (l_tier1 a) - 1) = l_tier0 a` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[l_tier1; tier_arr]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= dt_pos64 t (l_tier1 a)` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `SUC (dt_nb t)` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `1 = SUC 0` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[LE_SUC; LE_0]];
      ASM_REWRITE_TAC[LE_SUC_LT]]; ALL_TAC] THEN
  SUBGOAL_THEN `(dt_pos64 t (l_tier1 a) - 1) + 1 = dt_pos64 t (l_tier1 a)` ASSUME_TAC THENL
   [MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `dt_nb t <= dt_pos64 t (l_tier1 a) - 1` ASSUME_TAC THENL
   [SUBGOAL_THEN `dt_nb t + 1 <= (dt_pos64 t (l_tier1 a) - 1) + 1` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ADD1; LE_SUC_LT] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[LE_ADD_RCANCEL] THEN DISCH_THEN ACCEPT_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `dt_pos64 t (l_tier1 a) - 1 < dt_nb t + dt_nw t` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `dt_pos64 t (l_tier1 a)` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `dt_pos64 t (l_tier1 a) - 1 <= (dt_pos64 t (l_tier1 a) - 1) + 1` MP_TAC THENL
       [REWRITE_TAC[LE_ADD]; ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
  MP_TAC (SPECL [`t:abi_desc_table`; `dt_pos64 t (l_tier1 a) - 1`] DT_DOM64_WAT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[ASSUME `dt_w_at t (dt_pos64 t (l_tier1 a) - 1) = l_tier0 a`] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: `AguaLPhysicalLayout.v`                                           *)
(* ------------------------------------------------------------------------- *)
let phys_layout_INDUCT, phys_layout_RECURSION = define_type
  "phys_layout = MK_phys_layout abi_desc_table num (num->num) (num->num) num num num";;

let pl_table      = new_recursive_definition phys_layout_RECURSION `pl_table      (MK_phys_layout t ta aa sz sl sh ea) = t`;;
let pl_table_addr = new_recursive_definition phys_layout_RECURSION `pl_table_addr (MK_phys_layout t ta aa sz sl sh ea) = ta`;;
let pl_arr_addr   = new_recursive_definition phys_layout_RECURSION `pl_arr_addr   (MK_phys_layout t ta aa sz sl sh ea) = aa`;;
let pl_arr_size   = new_recursive_definition phys_layout_RECURSION `pl_arr_size   (MK_phys_layout t ta aa sz sl sh ea) = sz`;;
let pl_stack_low  = new_recursive_definition phys_layout_RECURSION `pl_stack_low  (MK_phys_layout t ta aa sz sl sh ea) = sl`;;
let pl_stack_high = new_recursive_definition phys_layout_RECURSION `pl_stack_high (MK_phys_layout t ta aa sz sl sh ea) = sh`;;
let pl_entry_args = new_recursive_definition phys_layout_RECURSION `pl_entry_args (MK_phys_layout t ta aa sz sl sh ea) = ea`;;

let pl_desc_end = new_definition
 `pl_desc_end g =
    pl_table_addr g + 16 + 24 * (dt_nb (pl_table g) + dt_nw (pl_table g)) +
    8 * dt_rom_words (pl_table g)`;;

let pl_result_start = new_definition `pl_result_start g = pl_desc_end g`;;

let pl_global_start = new_definition
 `pl_global_start g = pl_result_start g + 8 * dt_nxres (pl_table g)`;;

let pl_table_end = new_definition
 `pl_table_end g = pl_global_start g + 8 * dt_ng (pl_table g) + 8 * pl_entry_args g`;;

let pl_in_table = new_definition
 `pl_in_table g x <=> pl_table_addr g <= x /\ x < pl_table_end g`;;

let pl_in_stack = new_definition
 `pl_in_stack g x <=> pl_stack_low g <= x /\ x < pl_stack_high g`;;

let pl_in_array = new_definition
 `pl_in_array g p x <=>
    pl_arr_addr g p <= x /\
    x < pl_arr_addr g p + dt_width (pl_table g) p * pl_arr_size g p`;;

let pl_in_byte_array = new_definition
 `pl_in_byte_array g p x <=>
    pl_arr_addr g p <= x /\ x < pl_arr_addr g p + pl_arr_size g p`;;

let pl_in_word_array = new_definition
 `pl_in_word_array g p x <=>
    pl_arr_addr g p <= x /\ x < pl_arr_addr g p + 8 * pl_arr_size g p`;;

let pl_in_arrays = new_definition
 `pl_in_arrays g x <=> ?p. p < dt_nb (pl_table g) + dt_nw (pl_table g) /\ pl_in_array g p x`;;

(* Full 10-field `AguaLPhysicalLayout.LayoutOk` invariant *)
let pl_layout_ok = new_definition
 `pl_layout_ok g <=>
    pl_table_end g < WORD64_MOD /\
    pl_stack_high g < WORD64_MOD /\
    pl_stack_low g <= pl_stack_high g /\
    (!p. p < dt_nb (pl_table g) + dt_nw (pl_table g) ==>
         pl_arr_addr g p + dt_width (pl_table g) p * pl_arr_size g p < WORD64_MOD) /\
    (!x. pl_in_table g x ==> ~(pl_in_stack g x)) /\
    (!x. pl_in_table g x ==> ~(pl_in_arrays g x)) /\
    (!x. pl_in_stack g x ==> ~(pl_in_arrays g x)) /\
    (!p q x. p < dt_nb (pl_table g) + dt_nw (pl_table g) /\
             q < dt_nb (pl_table g) + dt_nw (pl_table g) /\
             ~(p = q) /\ pl_in_array g p x ==>
             ~(pl_in_array g q x)) /\
    (!a. dt_dom64 (pl_table g) a ==>
         dt_min64 (pl_table g) a <= pl_arr_size g (dt_pos64 (pl_table g) a)) /\
    (!a off. dt_dom64 (pl_table g) a /\ dt_tbl64 (pl_table g) a = SOME off ==>
             pl_arr_addr g (dt_pos64 (pl_table g) a) = pl_table_addr g + off)`;;

let PL_BYTE_WIDTH = prove
 (`!t p. p < dt_nb t ==> dt_width t p = 1`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[dt_width]);;

let PL_WORD_WIDTH = prove
 (`!t p. dt_nb t <= p ==> dt_width t p = 8`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dt_width] THEN
  SUBGOAL_THEN `~(p < dt_nb t)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NOT_LT]; ASM_REWRITE_TAC[]]);;

let PL_BYTE_ARRAY_IFF = prove
 (`!g p x. p < dt_nb (pl_table g) ==> (pl_in_byte_array g p x <=> pl_in_array g p x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[pl_in_byte_array; pl_in_array; PL_BYTE_WIDTH; MULT_CLAUSES]);;

let PL_WORD_ARRAY_IFF = prove
 (`!g p x. dt_nb (pl_table g) <= p ==> (pl_in_word_array g p x <=> pl_in_array g p x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[pl_in_word_array; pl_in_array; PL_WORD_WIDTH]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: `AguaLAbiLayout.v` & `AguaLAbiGeometry.v`                         *)
(* ------------------------------------------------------------------------- *)
let ABI_SLOT      = new_definition `ABI_SLOT = 34359738368`;;          (* 2^35 *)
let ABI_STACK     = new_definition `ABI_STACK = 1073741824`;;          (* 2^30 *)
let ABI_WORDS     = new_definition `ABI_WORDS = 4294967296`;;          (* 2^32 *)
let ABI_HALF_SLOT = new_definition `ABI_HALF_SLOT = 2147483648`;;      (* 2^31 *)
let ABI_FUEL      = new_definition `ABI_FUEL = 4611686018427387903`;;  (* 2^62 - 1 *)
let ABI_INL       = new_definition `ABI_INL = 1`;;
let ABI_FUEL_M    = new_definition `ABI_FUEL_M = ABI_FUEL - ABI_INL`;;

let ABI_CONSTANTS_POW = prove
 (`ABI_SLOT = 2 EXP 35 /\
   ABI_STACK = 2 EXP 30 /\
   ABI_WORDS = 2 EXP 32 /\
   ABI_HALF_SLOT = 2 EXP 31`,
  REWRITE_TAC[ABI_SLOT; ABI_STACK; ABI_WORDS; ABI_HALF_SLOT] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let ABI_CONSTANTS_ARITH = prove
 (`8 * ABI_WORDS = ABI_SLOT /\
   ABI_HALF_SLOT < ABI_SLOT /\
   ABI_STACK < ABI_SLOT /\
   ABI_FUEL_M + ABI_INL = ABI_FUEL /\
   0 < ABI_SLOT /\
   0 < ABI_HALF_SLOT /\
   ABI_HALF_SLOT <= ABI_WORDS /\
   ABI_HALF_SLOT <= ABI_SLOT`,
  REWRITE_TAC[ABI_SLOT; ABI_STACK; ABI_WORDS; ABI_HALF_SLOT; ABI_FUEL; ABI_INL; ABI_FUEL_M] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let abi_nbuf = new_definition `abi_nbuf t = if dt_nb t <= 2 then dt_nb t else 2`;;
let abi_slot_of = new_definition `abi_slot_of t p = (p + 2) - abi_nbuf t`;;

let abi_nslot = new_definition
 `abi_nslot t =
    abi_slot_of t (dt_nb t + dt_nw t) -
    (match dt_tbl t with | SOME p -> 1 | NONE -> 0)`;;

let abi_sz = new_definition
 `abi_sz t a =
    match dt_tbl64 t a with
    | SOME c -> dt_min64 t a
    | NONE -> ABI_WORDS`;;

let abi_off = new_definition
 `abi_off t p =
    match dt_tbl64 t (dt_w_at t p) with
    | SOME c -> c
    | NONE -> ABI_SLOT * abi_slot_of t p`;;

let abi_need = new_definition `abi_need t = ABI_SLOT * abi_nslot t`;;

let abi_table_save_end = new_definition
 `abi_table_save_end t =
    16 + 24 * (dt_nb t + dt_nw t) + 8 * dt_rom_words t +
    8 * dt_nxres t + 8 * dt_ng t + 32`;;

let abi_tbl_ok = new_definition
 `abi_tbl_ok t <=>
    match dt_tbl t with
    | NONE -> T
    | SOME p ->
        abi_table_save_end t <= SND p /\
        SND p + 8 * dt_min64 t (l_tier0 (FST p)) <= ABI_HALF_SLOT /\
        dt_lmap t (l_array_code (l_tier0 (FST p))) = SOME ((dt_nb t + dt_nw t) - 1) /\
        dt_nb t < dt_nb t + dt_nw t`;;

let abi_tab_ok = new_definition
 `abi_tab_ok t <=>
    dt_nb t = 2 /\
    abi_table_save_end t <= ABI_HALF_SLOT /\
    abi_need t < WORD64_MOD /\
    ALL (\kv. SND kv < ABI_HALF_SLOT) (dt_mins t) /\
    abi_tbl_ok t`;;

let abi_layout = new_definition
 `abi_layout t base input input_len pins pin_len =
    MK_phys_layout t base
      (\p. if p = 0 then input else if p = 1 then pins else base + abi_off t p)
      (\p. if p = 0 then input_len else if p = 1 then pin_len else abi_sz t (dt_w_at t p))
      (base + ABI_SLOT) (base + ABI_SLOT + ABI_STACK) 0`;;

let abi_geom = new_definition
 `abi_geom t base region_len input input_len pins pin_len <=>
    abi_need t <= region_len /\
    base + region_len < WORD64_MOD /\
    input + input_len < WORD64_MOD /\
    pins + pin_len < WORD64_MOD /\
    (!x. input <= x /\ x < input + input_len ==> x < base \/ base + region_len <= x) /\
    (!x. pins <= x /\ x < pins + pin_len ==> x < base \/ base + region_len <= x) /\
    (!x. input <= x /\ x < input + input_len ==> ~(pins <= x /\ x < pins + pin_len))`;;

let abi_in_slot = new_definition
 `abi_in_slot base j x <=> base + ABI_SLOT * j <= x /\ x < base + ABI_SLOT * j + ABI_SLOT`;;

let abi_in_tbl = new_definition
 `abi_in_tbl t base x <=> base + abi_table_save_end t <= x /\ x < base + ABI_HALF_SLOT`;;

let ABI_SLOT_INDEX = prove
 (`!t p. dt_nb t = 2 ==> abi_slot_of t p = p`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[abi_slot_of; abi_nbuf; LE_REFL; ADD_SUB]);;

let ABI_LAYOUT_WORD_ADDR = prove
 (`!t base input input_len pins pin_len p.
     2 <= p ==>
     pl_arr_addr (abi_layout t base input input_len pins pin_len) p = base + abi_off t p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abi_layout; pl_arr_addr] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `2 <= p` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `2 <= p` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let ABI_LAYOUT_WORD_SIZE = prove
 (`!t base input input_len pins pin_len p.
     2 <= p ==>
     pl_arr_size (abi_layout t base input input_len pins pin_len) p = abi_sz t (dt_w_at t p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abi_layout; pl_arr_size] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `2 <= p` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `2 <= p` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let ABI_SLOT_UNIQUE = prove
 (`!base j k x. abi_in_slot base j x /\ abi_in_slot base k x ==> j = k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abi_in_slot] THEN STRIP_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 ASSUME_TAC ACCEPT_TAC)
    (SPECL [`j:num`; `k:num`] ABI_NAT_TRICHOTOMY) THENL
   [SUBGOAL_THEN `F` CONTR_TAC THEN
    MATCH_MP_TAC ABI_DISJOINT_LT_LE THEN
    MAP_EVERY EXISTS_TAC [`base + ABI_SLOT * j + ABI_SLOT`; `base + ABI_SLOT * k`; `x:num`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN
      MATCH_MP_TAC ABI_MUL_STEP_LE THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    SUBGOAL_THEN `F` CONTR_TAC THEN
    MATCH_MP_TAC ABI_DISJOINT_LT_LE THEN
    MAP_EVERY EXISTS_TAC [`base + ABI_SLOT * k + ABI_SLOT`; `base + ABI_SLOT * j`; `x:num`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN
      MATCH_MP_TAC ABI_MUL_STEP_LE THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC]]);;

let ABI_SLOT_BELOW = prove
 (`!base j x n. abi_in_slot base j x /\ j < n ==> x < base + ABI_SLOT * n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abi_in_slot] THEN STRIP_TAC THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `base + ABI_SLOT * j + ABI_SLOT` THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN
    MATCH_MP_TAC ABI_MUL_STEP_LE THEN FIRST_ASSUM ACCEPT_TAC]);;

let ABI_SLOT_ABOVE = prove
 (`!base j x n. abi_in_slot base j x /\ n <= j ==> base + ABI_SLOT * n <= x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abi_in_slot] THEN STRIP_TAC THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `base + ABI_SLOT * j` THEN CONJ_TAC THENL
   [REWRITE_TAC[LE_ADD_LCANCEL] THEN MATCH_MP_TAC LE_MULT2 THEN
    ASM_REWRITE_TAC[LE_REFL];
    FIRST_ASSUM ACCEPT_TAC]);;

let DT_LOOKUP_MIN_BOUND = prove
 (`!xs key cap. 0 < cap /\ ALL (\kv. SND kv < cap) xs ==> dt_lookup_min key xs < cap`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[ALL; dt_lookup_min] THEN DISCH_THEN ACCEPT_TAC;
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL; dt_lookup_min] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    COND_CASES_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM (fun ih -> MATCH_MP_TAC ih THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)]]);;

let ABI_MIN64_BOUND = prove
 (`!t a. abi_tab_ok t ==> dt_min64 t a < ABI_HALF_SLOT`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abi_tab_ok; dt_min64] THEN STRIP_TAC THEN
  MATCH_MP_TAC DT_LOOKUP_MIN_BOUND THEN
  ASM_REWRITE_TAC[ABI_CONSTANTS_ARITH]);;

let ABI_SIZE_BOUND = prove
 (`!t a. abi_tab_ok t ==> abi_sz t a <= ABI_WORDS`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abi_sz] THEN
  STRUCT_CASES_TAC (ISPEC `dt_tbl64 t a` (cases "option")) THEN
  REWRITE_TAC[LE_REFL] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `ABI_HALF_SLOT` THEN
  REWRITE_TAC[ABI_CONSTANTS_ARITH] THEN
  MATCH_MP_TAC LT_IMP_LE THEN MATCH_MP_TAC ABI_MIN64_BOUND THEN FIRST_ASSUM ACCEPT_TAC);;

let ABI_SIZE_MINIMUM = prove
 (`!t a. abi_tab_ok t ==> dt_min64 t a <= abi_sz t a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abi_sz] THEN
  STRUCT_CASES_TAC (ISPEC `dt_tbl64 t a` (cases "option")) THEN
  REWRITE_TAC[LE_REFL] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `ABI_HALF_SLOT` THEN
  REWRITE_TAC[ABI_CONSTANTS_ARITH] THEN
  MATCH_MP_TAC LT_IMP_LE THEN MATCH_MP_TAC ABI_MIN64_BOUND THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 4: `AguaLAbiRelative.v`                                              *)
(* ------------------------------------------------------------------------- *)
let ABI_TABLE_RELATIVE_IDENTITY = prove
 (`!t a c. dt_tbl64 t a = SOME c ==> ?id. dt_tbl t = SOME (id, c) /\ a = l_tier0 id`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC (ISPEC `a:l_tiered` (cases "l_tiered")) THEN
  REWRITE_TAC[dt_tbl64; tier_hi; tier_arr; l_tier0] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `p:num#num` ASSUME_TAC)
    (ISPEC `dt_tbl t` (cases "option")) THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN
  BOOL_CASES_TAC `a1:bool` THEN REWRITE_TAC[distinctness "option"] THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"; injectivity "option"] THEN
  DISCH_TAC THEN EXISTS_TAC `FST (p:num#num)` THEN
  ASM_REWRITE_TAC[injectivity "option"] THEN
  ONCE_REWRITE_TAC[GSYM PAIR] THEN ASM_REWRITE_TAC[PAIR_EQ]);;

let ABI_CHECKED_RELATIVE = prove
 (`!t a c. abi_tab_ok t /\ dt_tbl64 t a = SOME c ==>
     abi_table_save_end t <= c /\
     c + 8 * dt_min64 t a <= ABI_HALF_SLOT /\
     dt_dom64 t a /\
     dt_pos64 t a = (dt_nb t + dt_nw t) - 1`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC (SPECL [`t:abi_desc_table`; `a:l_tiered`; `c:num`] ABI_TABLE_RELATIVE_IDENTITY) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN (X_CHOOSE_THEN `id:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC (ASSUME `abi_tab_ok t`) THEN
  REWRITE_TAC[abi_tab_ok; abi_tbl_ok] THEN ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[dt_dom64; dt_pos64] THEN
  SUBGOAL_THEN `dt_nb t + 1 <= ((dt_nb t + dt_nw t) - 1) + 1` MP_TAC THENL
   [SUBGOAL_THEN `((dt_nb t + dt_nw t) - 1) + 1 = dt_nb t + dt_nw t` SUBST1_TAC THENL
     [MATCH_MP_TAC SUB_ADD THEN MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `SUC (dt_nb t)` THEN CONJ_TAC THENL
       [SUBGOAL_THEN `1 = SUC 0` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[LE_SUC; LE_0]];
        REWRITE_TAC[LE_SUC_LT] THEN FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[GSYM ADD1; LE_SUC_LT] THEN FIRST_ASSUM ACCEPT_TAC];
    ASM_REWRITE_TAC[LE_ADD_RCANCEL] THEN DISCH_THEN ACCEPT_TAC]);;

let ABI_SLOTS_AT_LEAST_TWO = prove
 (`!t. abi_tab_ok t ==> 2 <= abi_nslot t`,
  GEN_TAC THEN REWRITE_TAC[abi_tab_ok; abi_tbl_ok; abi_nslot] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABI_SLOT_INDEX] THEN
  POP_ASSUM MP_TAC THEN
  STRUCT_CASES_TAC (ISPEC `dt_tbl t` (cases "option")) THENL
   [REWRITE_TAC[SUB_0; LE_ADD];
    REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `2 + 1 <= ((2 + dt_nw t) - 1) + 1` MP_TAC THENL
     [SUBGOAL_THEN `((2 + dt_nw t) - 1) + 1 = 2 + dt_nw t` SUBST1_TAC THENL
       [MATCH_MP_TAC SUB_ADD THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2` THEN
        REWRITE_TAC[LE_ADD] THEN CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[GSYM ADD1; LE_SUC_LT] THEN
        UNDISCH_TAC `dt_nb t < dt_nb t + dt_nw t` THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[LE_ADD_RCANCEL] THEN DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: `AguaLAbiArraySlots.v` & `AguaLAbiSeparation.v`                   *)
(* ------------------------------------------------------------------------- *)
let ABI_RELATIVE_POSITION_LAST = prove
 (`!t p c. dt_layout_ok t /\ abi_tab_ok t /\ p < dt_nb t + dt_nw t /\
           dt_tbl64 t (dt_w_at t p) = SOME c ==>
           p = (dt_nb t + dt_nw t) - 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`t:abi_desc_table`; `dt_w_at t p`; `c:num`] ABI_CHECKED_RELATIVE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN STRIP_ASSUME_TAC] THEN
  SUBGOAL_THEN `dt_lmap t (l_array_code (dt_w_at t p)) = SOME p` ASSUME_TAC THENL
   [MP_TAC (ASSUME `dt_layout_ok t`) THEN REWRITE_TAC[dt_layout_ok] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  UNDISCH_TAC `dt_pos64 t (dt_w_at t p) = (dt_nb t + dt_nw t) - 1` THEN
  ASM_REWRITE_TAC[dt_pos64]);;

let ABI_ORDINARY_POSITION_SLOT = prove
 (`!t p. dt_layout_ok t /\ abi_tab_ok t /\ p < dt_nb t + dt_nw t /\
         dt_tbl64 t (dt_w_at t p) = NONE ==>
         p < abi_nslot t`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ASSUME `abi_tab_ok t`) THEN REWRITE_TAC[abi_tab_ok] THEN STRIP_TAC THEN
  REWRITE_TAC[abi_nslot] THEN ASM_SIMP_TAC[ABI_SLOT_INDEX] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:num#num` ASSUME_TAC)
    (ISPEC `dt_tbl t` (cases "option")) THENL
   [ASM_REWRITE_TAC[SUB_0] THEN
    UNDISCH_TAC `p < dt_nb t + dt_nw t` THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `dt_tbl64 t (l_tier0 (FST (a:num#num))) = SOME (SND a)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[dt_tbl64; l_tier0; tier_hi; tier_arr]; ALL_TAC] THEN
    MP_TAC (SPECL [`t:abi_desc_table`; `l_tier0 (FST (a:num#num))`; `SND (a:num#num)`]
      ABI_CHECKED_RELATIVE) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN STRIP_ASSUME_TAC] THEN
    SUBGOAL_THEN `dt_w_at t (dt_pos64 t (l_tier0 (FST (a:num#num)))) = l_tier0 (FST a)`
      ASSUME_TAC THENL
     [MP_TAC (SPECL [`t:abi_desc_table`; `l_tier0 (FST (a:num#num))`] DT_POS64_BOUNDS) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(p = (dt_nb t + dt_nw t) - 1)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `dt_w_at t p = l_tier0 (FST (a:num#num))` ASSUME_TAC THENL
       [UNDISCH_TAC `dt_w_at t (dt_pos64 t (l_tier0 (FST (a:num#num)))) = l_tier0 (FST a)` THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
      UNDISCH_TAC `dt_tbl64 t (dt_w_at t p) = NONE` THEN
      ASM_REWRITE_TAC[distinctness "option"]; ALL_TAC] THEN
    MATCH_MP_TAC ABI_LT_SUB1_NEQ THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2` THEN CONJ_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[LE_ADD]];
      UNDISCH_TAC `p < dt_nb t + dt_nw t` THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
      UNDISCH_TAC `~(p = (dt_nb t + dt_nw t) - 1)` THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]]);;

let ABI_TABLE_FRAGMENT_SLOT = prove
 (`!t base x. abi_in_tbl t base x ==> abi_in_slot base 0 x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abi_in_tbl; abi_in_slot; MULT_CLAUSES; ADD_CLAUSES] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `base + abi_table_save_end t` THEN
    ASM_REWRITE_TAC[LE_ADD];
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `base + ABI_HALF_SLOT` THEN
    ASM_REWRITE_TAC[LE_ADD_LCANCEL; ABI_CONSTANTS_ARITH]]);;

let ABI_WORD_LOCATIONS = prove
 (`!t base input input_len pins pin_len p x.
     dt_layout_ok t /\ abi_tab_ok t /\ 2 <= p /\ p < dt_nb t + dt_nw t /\
     pl_in_word_array (abi_layout t base input input_len pins pin_len) p x ==>
     (dt_tbl64 t (dt_w_at t p) = NONE /\ p < abi_nslot t /\ abi_in_slot base p x) \/
     (?c. dt_tbl64 t (dt_w_at t p) = SOME c /\ abi_in_tbl t base x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pl_in_word_array] THEN STRIP_TAC THEN
  MP_TAC (ASSUME `abi_tab_ok t`) THEN REWRITE_TAC[abi_tab_ok] THEN STRIP_TAC THEN
  UNDISCH_TAC `pl_arr_addr (abi_layout t base input input_len pins pin_len) p <= x` THEN
  UNDISCH_TAC `x < pl_arr_addr (abi_layout t base input input_len pins pin_len) p +
                   8 * pl_arr_size (abi_layout t base input input_len pins pin_len) p` THEN
  ASM_SIMP_TAC[ABI_LAYOUT_WORD_ADDR; ABI_LAYOUT_WORD_SIZE; abi_off; abi_sz] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:num` ASSUME_TAC)
    (ISPEC `dt_tbl64 t (dt_w_at t p)` (cases "option")) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THENL
   [DISJ1_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ABI_ORDINARY_POSITION_SLOT THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[abi_in_slot] THEN
      UNDISCH_TAC `base + ABI_SLOT * abi_slot_of t p <= x` THEN
      UNDISCH_TAC `x < (base + ABI_SLOT * abi_slot_of t p) + 8 * ABI_WORDS` THEN
      ASM_SIMP_TAC[ABI_SLOT_INDEX; ABI_CONSTANTS_ARITH; GSYM ADD_ASSOC] THEN
      DISCH_TAC THEN DISCH_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISJ2_TAC THEN EXISTS_TAC `a:num` THEN REWRITE_TAC[abi_in_tbl] THEN
    MP_TAC (SPECL [`t:abi_desc_table`; `dt_w_at t p`; `a:num`] ABI_CHECKED_RELATIVE) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN STRIP_ASSUME_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `base + a` THEN
      ASM_REWRITE_TAC[LE_ADD_LCANCEL];
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `(base + a) + 8 * dt_min64 t (dt_w_at t p)` THEN
      ASM_REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL]]]);;

let ABI_WORD_REGION = prove
 (`!t base input input_len pins pin_len p x.
     dt_layout_ok t /\ abi_tab_ok t /\ 2 <= p /\ p < dt_nb t + dt_nw t /\
     pl_in_word_array (abi_layout t base input input_len pins pin_len) p x ==>
     base + abi_table_save_end t <= x /\ x < base + abi_need t`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC (ASSUME `abi_tab_ok t`) THEN REWRITE_TAC[abi_tab_ok] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC (SPEC `t:abi_desc_table` ABI_SLOTS_AT_LEAST_TWO) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC (SPECL [`t:abi_desc_table`; `base:num`; `input:num`; `input_len:num`;
                 `pins:num`; `pin_len:num`; `p:num`; `x:num`] ABI_WORD_LOCATIONS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN (DISJ_CASES_THEN2 STRIP_ASSUME_TAC (X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC)) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `base + ABI_SLOT * 2` THEN CONJ_TAC THENL
       [REWRITE_TAC[LE_ADD_LCANCEL] THEN MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC `ABI_HALF_SLOT` THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `ABI_SLOT` THEN
          REWRITE_TAC[ABI_CONSTANTS_ARITH] THEN
          REWRITE_TAC[ABI_SLOT] THEN CONV_TAC NUM_REDUCE_CONV];
        MATCH_MP_TAC ABI_SLOT_ABOVE THEN EXISTS_TAC `p:num` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[abi_need] THEN MATCH_MP_TAC ABI_SLOT_BELOW THEN
      EXISTS_TAC `p:num` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    CONJ_TAC THENL
     [MP_TAC (ASSUME `abi_in_tbl t base x`) THEN REWRITE_TAC[abi_in_tbl] THEN
      STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[abi_need] THEN MATCH_MP_TAC ABI_SLOT_BELOW THEN
      EXISTS_TAC `0` THEN CONJ_TAC THENL
       [MATCH_MP_TAC ABI_TABLE_FRAGMENT_SLOT THEN EXISTS_TAC `t:abi_desc_table` THEN
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2` THEN CONJ_TAC THENL
         [CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC]]]]);;

let ABI_WORD_DISJOINT = prove
 (`!t base input input_len pins pin_len p q x.
     dt_layout_ok t /\ abi_tab_ok t /\
     2 <= p /\ p < dt_nb t + dt_nw t /\
     2 <= q /\ q < dt_nb t + dt_nw t /\
     ~(p = q) /\
     pl_in_word_array (abi_layout t base input input_len pins pin_len) p x ==>
     ~(pl_in_word_array (abi_layout t base input input_len pins pin_len) q x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`t:abi_desc_table`; `base:num`; `input:num`; `input_len:num`;
                 `pins:num`; `pin_len:num`; `p:num`; `x:num`] ABI_WORD_LOCATIONS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC (SPECL [`t:abi_desc_table`; `base:num`; `input:num`; `input_len:num`;
                 `pins:num`; `pin_len:num`; `q:num`; `x:num`] ABI_WORD_LOCATIONS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN (DISJ_CASES_THEN2 STRIP_ASSUME_TAC (X_CHOOSE_THEN `cq:num` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN (DISJ_CASES_THEN2 STRIP_ASSUME_TAC (X_CHOOSE_THEN `cp:num` STRIP_ASSUME_TAC)) THENL
   [UNDISCH_TAC `~(p = (q:num))` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC ABI_SLOT_UNIQUE THEN MAP_EVERY EXISTS_TAC [`base:num`; `x:num`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN `0 = (q:num)` ASSUME_TAC THENL
     [MATCH_MP_TAC ABI_SLOT_UNIQUE THEN MAP_EVERY EXISTS_TAC [`base:num`; `x:num`] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ABI_TABLE_FRAGMENT_SLOT THEN EXISTS_TAC `t:abi_desc_table` THEN
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
    UNDISCH_TAC `2 <= q` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `q = 0` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    SUBGOAL_THEN `(p:num) = 0` ASSUME_TAC THENL
     [MATCH_MP_TAC ABI_SLOT_UNIQUE THEN MAP_EVERY EXISTS_TAC [`base:num`; `x:num`] THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC ABI_TABLE_FRAGMENT_SLOT THEN EXISTS_TAC `t:abi_desc_table` THEN
        FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
    UNDISCH_TAC `2 <= p` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    SUBGOAL_THEN `p = (dt_nb t + dt_nw t) - 1` ASSUME_TAC THENL
     [MATCH_MP_TAC ABI_RELATIVE_POSITION_LAST THEN EXISTS_TAC `cp:num` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `q = (dt_nb t + dt_nw t) - 1` ASSUME_TAC THENL
     [MATCH_MP_TAC ABI_RELATIVE_POSITION_LAST THEN EXISTS_TAC `cq:num` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC `~(p = (q:num))` THEN ASM_REWRITE_TAC[]]);;

let ABI_ARRAY_LOCATIONS = prove
 (`!t base input input_len pins pin_len p x.
     abi_tab_ok t /\ p < dt_nb t + dt_nw t /\
     pl_in_array (abi_layout t base input input_len pins pin_len) p x ==>
     (p = 0 /\ input <= x /\ x < input + input_len) \/
     (p = 1 /\ pins <= x /\ x < pins + pin_len) \/
     (2 <= p /\ pl_in_word_array (abi_layout t base input input_len pins pin_len) p x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ASSUME `abi_tab_ok t`) THEN REWRITE_TAC[abi_tab_ok] THEN STRIP_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC)
    (SPEC `p:num` ABI_NAT_CASE_012) THENL
   [DISJ1_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC `pl_in_array (abi_layout t base input input_len pins pin_len) p x` THEN
    ASM_REWRITE_TAC[pl_in_array; abi_layout; pl_arr_addr; pl_arr_size; pl_table; dt_width] THEN
    SUBGOAL_THEN `0 < 2` ASSUME_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN ACCEPT_TAC];
    DISJ2_TAC THEN DISJ1_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC `pl_in_array (abi_layout t base input input_len pins pin_len) p x` THEN
    ASM_REWRITE_TAC[pl_in_array; abi_layout; pl_arr_addr; pl_arr_size; pl_table; dt_width] THEN
    SUBGOAL_THEN `~(1 = 0) /\ 1 < 2` STRIP_ASSUME_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN ACCEPT_TAC];
    DISJ2_TAC THEN DISJ2_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC `pl_in_array (abi_layout t base input input_len pins pin_len) p x` THEN
    SUBGOAL_THEN `dt_nb (pl_table (abi_layout t base input input_len pins pin_len)) <= p`
      ASSUME_TAC THENL
     [ASM_REWRITE_TAC[abi_layout; pl_table]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM PL_WORD_ARRAY_IFF] THEN DISCH_THEN ACCEPT_TAC]);;

let ABI_WORD_INSIDE_REGION = prove
 (`!t base region_len input input_len pins pin_len p x.
     dt_layout_ok t /\ abi_tab_ok t /\
     abi_geom t base region_len input input_len pins pin_len /\
     2 <= p /\ p < dt_nb t + dt_nw t /\
     pl_in_word_array (abi_layout t base input input_len pins pin_len) p x ==>
     base <= x /\ x < base + region_len`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC (SPECL [`t:abi_desc_table`; `base:num`; `input:num`; `input_len:num`;
                 `pins:num`; `pin_len:num`; `p:num`; `x:num`] ABI_WORD_REGION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN STRIP_ASSUME_TAC] THEN
  MP_TAC (ASSUME `abi_geom t base region_len input input_len pins pin_len`) THEN
  REWRITE_TAC[abi_geom] THEN DISCH_THEN STRIP_ASSUME_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `base + abi_table_save_end t` THEN
    ASM_REWRITE_TAC[LE_ADD];
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `base + abi_need t` THEN
    ASM_REWRITE_TAC[LE_ADD_LCANCEL]]);;

let ABI_ARRAYS_DISJOINT = prove
 (`!t base region_len input input_len pins pin_len p q x.
     dt_layout_ok t /\ abi_tab_ok t /\
     abi_geom t base region_len input input_len pins pin_len /\
     p < dt_nb t + dt_nw t /\ q < dt_nb t + dt_nw t /\ ~(p = q) /\
     pl_in_array (abi_layout t base input input_len pins pin_len) p x ==>
     ~(pl_in_array (abi_layout t base input input_len pins pin_len) q x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ASSUME `abi_geom t base region_len input input_len pins pin_len`) THEN
  REWRITE_TAC[abi_geom] THEN STRIP_TAC THEN
  MP_TAC (SPECL [`t:abi_desc_table`; `base:num`; `input:num`; `input_len:num`;
                 `pins:num`; `pin_len:num`; `p:num`; `x:num`] ABI_ARRAY_LOCATIONS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC (SPECL [`t:abi_desc_table`; `base:num`; `input:num`; `input_len:num`;
                 `pins:num`; `pin_len:num`; `q:num`; `x:num`] ABI_ARRAY_LOCATIONS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
    (DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC)) THEN
  DISCH_THEN (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
    (DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC)) THENL
   [(* p=0, q=0 *)
    UNDISCH_TAC `~(p = (q:num))` THEN ASM_REWRITE_TAC[];
    (* p=1, q=0 *)
    UNDISCH_TAC `!x. input <= x /\ x < input + input_len ==> ~(pins <= x /\ x < pins + pin_len)` THEN
    DISCH_THEN (MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[];
    (* 2<=p, q=0 *)
    MP_TAC (SPECL [`t:abi_desc_table`; `base:num`; `region_len:num`; `input:num`;
                   `input_len:num`; `pins:num`; `pin_len:num`; `p:num`; `x:num`]
      ABI_WORD_INSIDE_REGION) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN STRIP_ASSUME_TAC] THEN
    UNDISCH_TAC `!x. input <= x /\ x < input + input_len ==> x < base \/ base + region_len <= x` THEN
    DISCH_THEN (MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THEN
    MATCH_MP_TAC ABI_DISJOINT_LT_LE THENL
     [MAP_EVERY EXISTS_TAC [`base:num`; `base:num`; `x:num`] THEN
      ASM_REWRITE_TAC[LE_REFL];
      MAP_EVERY EXISTS_TAC [`base + region_len`; `base + region_len`; `x:num`] THEN
      ASM_REWRITE_TAC[LE_REFL]];
    (* p=0, q=1 *)
    UNDISCH_TAC `!x. input <= x /\ x < input + input_len ==> ~(pins <= x /\ x < pins + pin_len)` THEN
    DISCH_THEN (MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[];
    (* p=1, q=1 *)
    UNDISCH_TAC `~(p = (q:num))` THEN ASM_REWRITE_TAC[];
    (* 2<=p, q=1 *)
    MP_TAC (SPECL [`t:abi_desc_table`; `base:num`; `region_len:num`; `input:num`;
                   `input_len:num`; `pins:num`; `pin_len:num`; `p:num`; `x:num`]
      ABI_WORD_INSIDE_REGION) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN STRIP_ASSUME_TAC] THEN
    UNDISCH_TAC `!x. pins <= x /\ x < pins + pin_len ==> x < base \/ base + region_len <= x` THEN
    DISCH_THEN (MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THEN
    MATCH_MP_TAC ABI_DISJOINT_LT_LE THENL
     [MAP_EVERY EXISTS_TAC [`base:num`; `base:num`; `x:num`] THEN
      ASM_REWRITE_TAC[LE_REFL];
      MAP_EVERY EXISTS_TAC [`base + region_len`; `base + region_len`; `x:num`] THEN
      ASM_REWRITE_TAC[LE_REFL]];
    (* p=0, 2<=q *)
    MP_TAC (SPECL [`t:abi_desc_table`; `base:num`; `region_len:num`; `input:num`;
                   `input_len:num`; `pins:num`; `pin_len:num`; `q:num`; `x:num`]
      ABI_WORD_INSIDE_REGION) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN STRIP_ASSUME_TAC] THEN
    UNDISCH_TAC `!x. input <= x /\ x < input + input_len ==> x < base \/ base + region_len <= x` THEN
    DISCH_THEN (MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THEN
    MATCH_MP_TAC ABI_DISJOINT_LT_LE THENL
     [MAP_EVERY EXISTS_TAC [`base:num`; `base:num`; `x:num`] THEN
      ASM_REWRITE_TAC[LE_REFL];
      MAP_EVERY EXISTS_TAC [`base + region_len`; `base + region_len`; `x:num`] THEN
      ASM_REWRITE_TAC[LE_REFL]];
    (* p=1, 2<=q *)
    MP_TAC (SPECL [`t:abi_desc_table`; `base:num`; `region_len:num`; `input:num`;
                   `input_len:num`; `pins:num`; `pin_len:num`; `q:num`; `x:num`]
      ABI_WORD_INSIDE_REGION) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN STRIP_ASSUME_TAC] THEN
    UNDISCH_TAC `!x. pins <= x /\ x < pins + pin_len ==> x < base \/ base + region_len <= x` THEN
    DISCH_THEN (MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THEN
    MATCH_MP_TAC ABI_DISJOINT_LT_LE THENL
     [MAP_EVERY EXISTS_TAC [`base:num`; `base:num`; `x:num`] THEN
      ASM_REWRITE_TAC[LE_REFL];
      MAP_EVERY EXISTS_TAC [`base + region_len`; `base + region_len`; `x:num`] THEN
      ASM_REWRITE_TAC[LE_REFL]];
    (* 2<=p, 2<=q *)
    MP_TAC (SPECL [`t:abi_desc_table`; `base:num`; `input:num`; `input_len:num`;
                   `pins:num`; `pin_len:num`; `p:num`; `q:num`; `x:num`] ABI_WORD_DISJOINT) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 6: `AguaLAbiArrayBounds.v` & `AguaLAbiLayoutOk.v`                    *)
(* ------------------------------------------------------------------------- *)
let ABI_WORD_ENDPOINT = prove
 (`!t base input input_len pins pin_len p.
     dt_layout_ok t /\ abi_tab_ok t /\ 2 <= p /\ p < dt_nb t + dt_nw t ==>
     pl_arr_addr (abi_layout t base input input_len pins pin_len) p +
       8 * pl_arr_size (abi_layout t base input input_len pins pin_len) p <=
     base + abi_need t`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ASSUME `abi_tab_ok t`) THEN REWRITE_TAC[abi_tab_ok] THEN STRIP_TAC THEN
  MP_TAC (SPEC `t:abi_desc_table` ABI_SLOTS_AT_LEAST_TWO) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  ASM_SIMP_TAC[ABI_LAYOUT_WORD_ADDR; ABI_LAYOUT_WORD_SIZE; abi_off; abi_sz; abi_need] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:num` ASSUME_TAC)
    (ISPEC `dt_tbl64 t (dt_w_at t p)` (cases "option")) THEN
  ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[ABI_SLOT_INDEX; ABI_CONSTANTS_ARITH; GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN
    MATCH_MP_TAC ABI_MUL_STEP_LE THEN
    MATCH_MP_TAC ABI_ORDINARY_POSITION_SLOT THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC (SPECL [`t:abi_desc_table`; `dt_w_at t p`; `a:num`] ABI_CHECKED_RELATIVE) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN STRIP_ASSUME_TAC] THEN
    REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `ABI_HALF_SLOT` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `ABI_SLOT` THEN
      REWRITE_TAC[ABI_CONSTANTS_ARITH] THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `ABI_SLOT * 2` THEN CONJ_TAC THENL
       [REWRITE_TAC[ABI_SLOT] THEN CONV_TAC NUM_REDUCE_CONV;
        MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[LE_REFL]]]]);;

let ABI_ARRAY_ENDPOINT = prove
 (`!t base region_len input input_len pins pin_len p.
     dt_layout_ok t /\ abi_tab_ok t /\
     abi_geom t base region_len input input_len pins pin_len /\
     p < dt_nb t + dt_nw t ==>
     pl_arr_addr (abi_layout t base input input_len pins pin_len) p +
       dt_width t p * pl_arr_size (abi_layout t base input input_len pins pin_len) p <
     WORD64_MOD`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ASSUME `abi_tab_ok t`) THEN REWRITE_TAC[abi_tab_ok] THEN STRIP_TAC THEN
  MP_TAC (ASSUME `abi_geom t base region_len input input_len pins pin_len`) THEN
  REWRITE_TAC[abi_geom] THEN STRIP_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC)
    (SPEC `p:num` ABI_NAT_CASE_012) THENL
   [ASM_REWRITE_TAC[abi_layout; pl_arr_addr; pl_arr_size; dt_width] THEN
    SUBGOAL_THEN `0 < 2` ASSUME_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[MULT_CLAUSES]];
    ASM_REWRITE_TAC[abi_layout; pl_arr_addr; pl_arr_size; dt_width] THEN
    SUBGOAL_THEN `~(1 = 0) /\ 1 < 2` STRIP_ASSUME_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[MULT_CLAUSES]];
    SUBGOAL_THEN `dt_width t p = 8` SUBST1_TAC THENL
     [MATCH_MP_TAC PL_WORD_WIDTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `base + region_len` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `base + abi_need t` THEN CONJ_TAC THENL
       [MATCH_MP_TAC ABI_WORD_ENDPOINT THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ASM_REWRITE_TAC[LE_ADD_LCANCEL]];
      FIRST_ASSUM ACCEPT_TAC]]);;

let ABI_TABLE_SIZE = prove
 (`!t base input input_len pins pin_len.
     pl_table_end (abi_layout t base input input_len pins pin_len) + 32 =
     base + abi_table_save_end t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[pl_table_end; pl_global_start; pl_result_start; pl_desc_end;
              abi_table_save_end; abi_layout; pl_table_addr; pl_table;
              pl_entry_args; MULT_CLAUSES; ADD_CLAUSES; ADD_ASSOC]);;

let ABI_TWO_SLOTS_IN_REGION = prove
 (`!t region_len. abi_tab_ok t /\ abi_need t <= region_len ==>
     ABI_SLOT + ABI_SLOT <= region_len`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPEC `t:abi_desc_table` ABI_SLOTS_AT_LEAST_TWO) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `abi_need t` THEN CONJ_TAC THENL
   [REWRITE_TAC[abi_need] THEN
    SUBGOAL_THEN `ABI_SLOT + ABI_SLOT = ABI_SLOT * 2` SUBST1_TAC THENL
     [SUBGOAL_THEN `2 = SUC (SUC 0)` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES];
      MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[LE_REFL]];
    FIRST_ASSUM ACCEPT_TAC]);;

let ABI_STACK_ARRAY_DISJOINT = prove
 (`!t base region_len input input_len pins pin_len x.
     dt_layout_ok t /\ abi_tab_ok t /\
     abi_geom t base region_len input input_len pins pin_len /\
     pl_in_stack (abi_layout t base input input_len pins pin_len) x ==>
     ~(pl_in_arrays (abi_layout t base input input_len pins pin_len) x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pl_in_stack; pl_in_arrays; abi_layout;
    pl_stack_low; pl_stack_high; pl_table] THEN
  STRIP_TAC THEN DISCH_THEN (X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  MP_TAC (ASSUME `abi_geom t base region_len input input_len pins pin_len`) THEN
  REWRITE_TAC[abi_geom] THEN STRIP_TAC THEN
  MP_TAC (SPECL [`t:abi_desc_table`; `region_len:num`] ABI_TWO_SLOTS_IN_REGION) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `base <= x /\ x < base + region_len` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `base + ABI_SLOT` THEN ASM_REWRITE_TAC[LE_ADD];
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `base + ABI_SLOT + ABI_STACK` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `base + ABI_SLOT + ABI_SLOT` THEN CONJ_TAC THENL
         [REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN
          MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[ABI_CONSTANTS_ARITH];
          ASM_REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL]]]]; ALL_TAC] THEN
  MP_TAC (SPECL [`t:abi_desc_table`; `base:num`; `input:num`; `input_len:num`;
                 `pins:num`; `pin_len:num`; `p:num`; `x:num`] ABI_ARRAY_LOCATIONS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[abi_layout] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
    (DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC)) THENL
   [UNDISCH_TAC `!x. input <= x /\ x < input + input_len ==> x < base \/ base + region_len <= x` THEN
    DISCH_THEN (MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THEN MATCH_MP_TAC ABI_DISJOINT_LT_LE THENL
     [MAP_EVERY EXISTS_TAC [`base:num`; `base:num`; `x:num`] THEN ASM_REWRITE_TAC[LE_REFL];
      MAP_EVERY EXISTS_TAC [`base + region_len`; `base + region_len`; `x:num`] THEN ASM_REWRITE_TAC[LE_REFL]];
    UNDISCH_TAC `!x. pins <= x /\ x < pins + pin_len ==> x < base \/ base + region_len <= x` THEN
    DISCH_THEN (MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THEN MATCH_MP_TAC ABI_DISJOINT_LT_LE THENL
     [MAP_EVERY EXISTS_TAC [`base:num`; `base:num`; `x:num`] THEN ASM_REWRITE_TAC[LE_REFL];
      MAP_EVERY EXISTS_TAC [`base + region_len`; `base + region_len`; `x:num`] THEN ASM_REWRITE_TAC[LE_REFL]];
    MP_TAC (SPECL [`t:abi_desc_table`; `base:num`; `input:num`; `input_len:num`;
                   `pins:num`; `pin_len:num`; `p:num`; `x:num`] ABI_WORD_LOCATIONS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN (DISJ_CASES_THEN2 STRIP_ASSUME_TAC (X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC)) THENL
     [SUBGOAL_THEN `base + ABI_SLOT * 2 <= x` ASSUME_TAC THENL
       [MATCH_MP_TAC ABI_SLOT_ABOVE THEN EXISTS_TAC `p:num` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC ABI_DISJOINT_LT_LE THEN
      MAP_EVERY EXISTS_TAC [`base + ABI_SLOT + ABI_STACK`; `base + ABI_SLOT * 2`; `x:num`] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        SUBGOAL_THEN `ABI_SLOT * 2 = ABI_SLOT + ABI_SLOT` SUBST1_TAC THENL
         [SUBGOAL_THEN `2 = SUC (SUC 0)` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
          REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES];
          REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN
          MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[ABI_CONSTANTS_ARITH]];
        FIRST_ASSUM ACCEPT_TAC];
      MP_TAC (ASSUME `abi_in_tbl t base x`) THEN REWRITE_TAC[abi_in_tbl] THEN STRIP_TAC THEN
      MATCH_MP_TAC ABI_DISJOINT_LT_LE THEN
      MAP_EVERY EXISTS_TAC [`base + ABI_HALF_SLOT`; `base + ABI_SLOT`; `x:num`] THEN
      ASM_REWRITE_TAC[LE_ADD_LCANCEL; ABI_CONSTANTS_ARITH]]]);;

let ABI_TABLE_ARRAY_DISJOINT = prove
 (`!t base region_len input input_len pins pin_len x.
     dt_layout_ok t /\ abi_tab_ok t /\
     abi_geom t base region_len input input_len pins pin_len /\
     pl_in_table (abi_layout t base input input_len pins pin_len) x ==>
     ~(pl_in_arrays (abi_layout t base input input_len pins pin_len) x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pl_in_table; pl_in_arrays] THEN
  STRIP_TAC THEN DISCH_THEN (X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  MP_TAC (ASSUME `abi_tab_ok t`) THEN REWRITE_TAC[abi_tab_ok] THEN STRIP_TAC THEN
  MP_TAC (ASSUME `abi_geom t base region_len input input_len pins pin_len`) THEN
  REWRITE_TAC[abi_geom] THEN STRIP_TAC THEN
  MP_TAC (SPECL [`t:abi_desc_table`; `region_len:num`] ABI_TWO_SLOTS_IN_REGION) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `pl_table_end (abi_layout t base input input_len pins pin_len) <=
                base + abi_table_save_end t` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ABI_TABLE_SIZE; LE_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN `base <= x /\ x < base + abi_table_save_end t` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `pl_table_addr (abi_layout t base input input_len pins pin_len) <= x` THEN
      REWRITE_TAC[abi_layout; pl_table_addr];
      MATCH_MP_TAC LTE_TRANS THEN
      EXISTS_TAC `pl_table_end (abi_layout t base input input_len pins pin_len)` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `x < base + region_len` ASSUME_TAC THENL
   [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `base + abi_table_save_end t` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[LE_ADD_LCANCEL] THEN MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `ABI_HALF_SLOT` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `ABI_SLOT` THEN
        REWRITE_TAC[ABI_CONSTANTS_ARITH] THEN MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC `ABI_SLOT + ABI_SLOT` THEN ASM_REWRITE_TAC[LE_ADD]]]; ALL_TAC] THEN
  MP_TAC (SPECL [`t:abi_desc_table`; `base:num`; `input:num`; `input_len:num`;
                 `pins:num`; `pin_len:num`; `p:num`; `x:num`] ABI_ARRAY_LOCATIONS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    UNDISCH_TAC `p < dt_nb (pl_table (abi_layout t base input input_len pins pin_len)) +
                     dt_nw (pl_table (abi_layout t base input input_len pins pin_len))` THEN
    REWRITE_TAC[abi_layout; pl_table]; ALL_TAC] THEN
  DISCH_THEN (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
    (DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC)) THENL
   [UNDISCH_TAC `!x. input <= x /\ x < input + input_len ==> x < base \/ base + region_len <= x` THEN
    DISCH_THEN (MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THEN MATCH_MP_TAC ABI_DISJOINT_LT_LE THENL
     [MAP_EVERY EXISTS_TAC [`base:num`; `base:num`; `x:num`] THEN ASM_REWRITE_TAC[LE_REFL];
      MAP_EVERY EXISTS_TAC [`base + region_len`; `base + region_len`; `x:num`] THEN ASM_REWRITE_TAC[LE_REFL]];
    UNDISCH_TAC `!x. pins <= x /\ x < pins + pin_len ==> x < base \/ base + region_len <= x` THEN
    DISCH_THEN (MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THEN MATCH_MP_TAC ABI_DISJOINT_LT_LE THENL
     [MAP_EVERY EXISTS_TAC [`base:num`; `base:num`; `x:num`] THEN ASM_REWRITE_TAC[LE_REFL];
      MAP_EVERY EXISTS_TAC [`base + region_len`; `base + region_len`; `x:num`] THEN ASM_REWRITE_TAC[LE_REFL]];
    MP_TAC (SPECL [`t:abi_desc_table`; `base:num`; `input:num`; `input_len:num`;
                   `pins:num`; `pin_len:num`; `p:num`; `x:num`] ABI_WORD_REGION) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      UNDISCH_TAC `p < dt_nb (pl_table (abi_layout t base input input_len pins pin_len)) +
                       dt_nw (pl_table (abi_layout t base input input_len pins pin_len))` THEN
      REWRITE_TAC[abi_layout; pl_table]; DISCH_THEN STRIP_ASSUME_TAC] THEN
    MATCH_MP_TAC ABI_DISJOINT_LT_LE THEN
    MAP_EVERY EXISTS_TAC [`base + abi_table_save_end t`; `base + abi_table_save_end t`; `x:num`] THEN
    ASM_REWRITE_TAC[LE_REFL]]);;

(* Capstone: `AguaLAbiLayoutOk.abi_layout_correct` *)
let ABI_LAYOUT_CORRECT = prove
 (`!t base region_len input input_len pins pin_len.
     dt_layout_ok t /\ abi_tab_ok t /\
     abi_geom t base region_len input input_len pins pin_len ==>
     pl_layout_ok (abi_layout t base input input_len pins pin_len)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ASSUME `abi_tab_ok t`) THEN REWRITE_TAC[abi_tab_ok] THEN STRIP_TAC THEN
  MP_TAC (ASSUME `abi_geom t base region_len input input_len pins pin_len`) THEN
  REWRITE_TAC[abi_geom] THEN STRIP_TAC THEN
  MP_TAC (SPECL [`t:abi_desc_table`; `region_len:num`] ABI_TWO_SLOTS_IN_REGION) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  REWRITE_TAC[pl_layout_ok] THEN REPEAT CONJ_TAC THENL
   [(* 1. pl_table_end < WORD64_MOD *)
    MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `base + region_len` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `base + abi_table_save_end t` THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM ABI_TABLE_SIZE; LE_ADD];
        REWRITE_TAC[LE_ADD_LCANCEL] THEN MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC `ABI_HALF_SLOT` THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `ABI_SLOT` THEN
          REWRITE_TAC[ABI_CONSTANTS_ARITH] THEN MATCH_MP_TAC LE_TRANS THEN
          EXISTS_TAC `ABI_SLOT + ABI_SLOT` THEN ASM_REWRITE_TAC[LE_ADD]]];
      FIRST_ASSUM ACCEPT_TAC];
    (* 2. pl_stack_high < WORD64_MOD *)
    REWRITE_TAC[abi_layout; pl_stack_high] THEN
    MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `base + region_len` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `base + ABI_SLOT + ABI_SLOT` THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN
        MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[ABI_CONSTANTS_ARITH];
        ASM_REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL]];
      FIRST_ASSUM ACCEPT_TAC];
    (* 3. pl_stack_low <= pl_stack_high *)
    REWRITE_TAC[abi_layout; pl_stack_low; pl_stack_high; GSYM ADD_ASSOC; LE_ADD_LCANCEL; LE_ADD];
    (* 4. array endpoints < WORD64_MOD *)
    GEN_TAC THEN
    SUBGOAL_THEN `pl_table (abi_layout t base input input_len pins pin_len) = t` SUBST1_TAC THENL
     [REWRITE_TAC[abi_layout; pl_table]; ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC ABI_ARRAY_ENDPOINT THEN
    EXISTS_TAC `region_len:num` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* 5. table disjoint from stack *)
    GEN_TAC THEN REWRITE_TAC[pl_in_table; pl_in_stack] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `x < base + ABI_HALF_SLOT` ASSUME_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `base + abi_table_save_end t` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LTE_TRANS THEN
        EXISTS_TAC `pl_table_end (abi_layout t base input input_len pins pin_len)` THEN
        ASM_REWRITE_TAC[GSYM ABI_TABLE_SIZE; LE_ADD];
        ASM_REWRITE_TAC[LE_ADD_LCANCEL]]; ALL_TAC] THEN
    MATCH_MP_TAC ABI_DISJOINT_LT_LE THEN
    MAP_EVERY EXISTS_TAC [`base + ABI_HALF_SLOT`; `base + ABI_SLOT`; `x:num`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[LE_ADD_LCANCEL; ABI_CONSTANTS_ARITH];
      UNDISCH_TAC `pl_stack_low (abi_layout t base input input_len pins pin_len) <= x` THEN
      REWRITE_TAC[abi_layout; pl_stack_low] THEN DISCH_THEN ACCEPT_TAC];
    (* 6. table disjoint from arrays *)
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ABI_TABLE_ARRAY_DISJOINT THEN
    EXISTS_TAC `region_len:num` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* 7. stack disjoint from arrays *)
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ABI_STACK_ARRAY_DISJOINT THEN
    EXISTS_TAC `region_len:num` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* 8. pairwise disjoint arrays *)
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `pl_table (abi_layout t base input input_len pins pin_len) = t` SUBST1_TAC THENL
     [REWRITE_TAC[abi_layout; pl_table]; ALL_TAC] THEN
    STRIP_TAC THEN
    MP_TAC (SPECL [`t:abi_desc_table`; `base:num`; `region_len:num`; `input:num`;
                   `input_len:num`; `pins:num`; `pin_len:num`; `p:num`; `q:num`; `x:num`]
      ABI_ARRAYS_DISJOINT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    (* 9. minimum size for all word arrays in domain *)
    GEN_TAC THEN
    SUBGOAL_THEN `pl_table (abi_layout t base input input_len pins pin_len) = t` SUBST1_TAC THENL
     [REWRITE_TAC[abi_layout; pl_table]; ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC (SPECL [`t:abi_desc_table`; `a:l_tiered`] DT_POS64_BOUNDS) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN STRIP_ASSUME_TAC] THEN
    SUBGOAL_THEN `2 <= dt_pos64 t a` ASSUME_TAC THENL
     [UNDISCH_TAC `dt_nb t <= dt_pos64 t a` THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[ABI_LAYOUT_WORD_SIZE] THEN
    MATCH_MP_TAC ABI_SIZE_MINIMUM THEN FIRST_ASSUM ACCEPT_TAC;
    (* 10. relative word-array base address *)
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `pl_table (abi_layout t base input input_len pins pin_len) = t` SUBST1_TAC THENL
     [REWRITE_TAC[abi_layout; pl_table]; ALL_TAC] THEN
    SUBGOAL_THEN `pl_table_addr (abi_layout t base input input_len pins pin_len) = base` SUBST1_TAC THENL
     [REWRITE_TAC[abi_layout; pl_table_addr]; ALL_TAC] THEN
    STRIP_TAC THEN
    MP_TAC (SPECL [`t:abi_desc_table`; `a:l_tiered`] DT_POS64_BOUNDS) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN STRIP_ASSUME_TAC] THEN
    SUBGOAL_THEN `2 <= dt_pos64 t a` ASSUME_TAC THENL
     [UNDISCH_TAC `dt_nb t <= dt_pos64 t a` THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[ABI_LAYOUT_WORD_ADDR; abi_off]]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let agua_l_abi_layout_theorems =
 [ "ABI_MUL_STEP_LE", ABI_MUL_STEP_LE;
   "ABI_NAT_CASE_012", ABI_NAT_CASE_012;
   "ABI_LT_SUB1_NEQ", ABI_LT_SUB1_NEQ;
   "ABI_NAT_TRICHOTOMY", ABI_NAT_TRICHOTOMY;
   "ABI_DISJOINT_LT_LE", ABI_DISJOINT_LT_LE;
   "L_ARRAY_CODE_INJ", L_ARRAY_CODE_INJ;
   "DT_FIND_CODE", DT_FIND_CODE;
   "DT_POS64_BOUNDS", DT_POS64_BOUNDS;
   "DT_DOM64_WAT", DT_DOM64_WAT;
   "DT_ADJACENT", DT_ADJACENT;
   "PL_BYTE_WIDTH", PL_BYTE_WIDTH;
   "PL_WORD_WIDTH", PL_WORD_WIDTH;
   "PL_BYTE_ARRAY_IFF", PL_BYTE_ARRAY_IFF;
   "PL_WORD_ARRAY_IFF", PL_WORD_ARRAY_IFF;
   "ABI_CONSTANTS_POW", ABI_CONSTANTS_POW;
   "ABI_CONSTANTS_ARITH", ABI_CONSTANTS_ARITH;
   "ABI_SLOT_INDEX", ABI_SLOT_INDEX;
   "ABI_LAYOUT_WORD_ADDR", ABI_LAYOUT_WORD_ADDR;
   "ABI_LAYOUT_WORD_SIZE", ABI_LAYOUT_WORD_SIZE;
   "ABI_SLOT_UNIQUE", ABI_SLOT_UNIQUE;
   "ABI_SLOT_BELOW", ABI_SLOT_BELOW;
   "ABI_SLOT_ABOVE", ABI_SLOT_ABOVE;
   "DT_LOOKUP_MIN_BOUND", DT_LOOKUP_MIN_BOUND;
   "ABI_MIN64_BOUND", ABI_MIN64_BOUND;
   "ABI_SIZE_BOUND", ABI_SIZE_BOUND;
   "ABI_SIZE_MINIMUM", ABI_SIZE_MINIMUM;
   "ABI_TABLE_RELATIVE_IDENTITY", ABI_TABLE_RELATIVE_IDENTITY;
   "ABI_CHECKED_RELATIVE", ABI_CHECKED_RELATIVE;
   "ABI_SLOTS_AT_LEAST_TWO", ABI_SLOTS_AT_LEAST_TWO;
   "ABI_RELATIVE_POSITION_LAST", ABI_RELATIVE_POSITION_LAST;
   "ABI_ORDINARY_POSITION_SLOT", ABI_ORDINARY_POSITION_SLOT;
   "ABI_TABLE_FRAGMENT_SLOT", ABI_TABLE_FRAGMENT_SLOT;
   "ABI_WORD_LOCATIONS", ABI_WORD_LOCATIONS;
   "ABI_WORD_REGION", ABI_WORD_REGION;
   "ABI_WORD_DISJOINT", ABI_WORD_DISJOINT;
   "ABI_ARRAY_LOCATIONS", ABI_ARRAY_LOCATIONS;
   "ABI_WORD_INSIDE_REGION", ABI_WORD_INSIDE_REGION;
   "ABI_ARRAYS_DISJOINT", ABI_ARRAYS_DISJOINT;
   "ABI_WORD_ENDPOINT", ABI_WORD_ENDPOINT;
   "ABI_ARRAY_ENDPOINT", ABI_ARRAY_ENDPOINT;
   "ABI_TABLE_SIZE", ABI_TABLE_SIZE;
   "ABI_TWO_SLOTS_IN_REGION", ABI_TWO_SLOTS_IN_REGION;
   "ABI_STACK_ARRAY_DISJOINT", ABI_STACK_ARRAY_DISJOINT;
   "ABI_TABLE_ARRAY_DISJOINT", ABI_TABLE_ARRAY_DISJOINT;
   "ABI_LAYOUT_CORRECT", ABI_LAYOUT_CORRECT ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed Agua L ABI layout theorem: " ^ name);
      Printf.printf "[AGUA L ABI LAYOUT VERIFIED] %s\n%!" name)
    agua_l_abi_layout_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in agua_l_abi_layout";;
