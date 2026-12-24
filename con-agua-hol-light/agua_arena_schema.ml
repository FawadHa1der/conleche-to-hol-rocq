(* ========================================================================= *)
(* agua_arena_schema.ml: Faithful HOL Light port of `AguaLArenaHandle.v` and *)
(* `AguaLArenaSchema.v` (`ConAgua/Arena/{Handle,Schema}.lean`) over genuine  *)
(* fixed-width `word64` and finite 32-bit `handle32` types.                  *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel (`arith.ml` +   *)
(* `calc_num.ml`), zero extra axioms, zero cheats.                           *)
(* ========================================================================= *)
open X64_words;;
open Agua_l_syntax;;
open Agua_arena_pool;;

let HANDLE32_MOD = new_definition `HANDLE32_MOD = 4294967296`;;

let HANDLE32_CONSTS = prove
 (`0 < HANDLE32_MOD /\ ~(HANDLE32_MOD = 0) /\ HANDLE32_MOD < WORD64_MOD /\
   2147483648 + 2147483648 = HANDLE32_MOD /\
   16 * 67108864 = 1073741824 /\
   1073741824 + 1073741824 = 2147483648 /\
   1073741824 * 256 + 256 < WORD64_MOD /\
   1073741824 * 256 < WORD64_MOD /\
   ~(2 = 0) /\ ~(16 = 0) /\ ~(67108864 = 0) /\ ~(1073741824 = 0) /\ ~(2147483648 = 0)`,
  REWRITE_TAC[HANDLE32_MOD; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let HANDLE32_EXISTS = prove
 (`?n. n < HANDLE32_MOD`,
  EXISTS_TAC `0` THEN REWRITE_TAC[HANDLE32_CONSTS]);;

let handle32_tybij = new_type_definition "handle32" ("mk_handle32", "dest_handle32") HANDLE32_EXISTS;;

let H32 = new_definition `H32 n = mk_handle32 (n MOD HANDLE32_MOD)`;;
let HU32 = new_definition `HU32 (h:handle32) = dest_handle32 h`;;

let HU32_LT = prove
 (`!h. HU32 h < HANDLE32_MOD`,
  GEN_TAC THEN REWRITE_TAC[HU32] THEN MESON_TAC[handle32_tybij]);;

let HU32_H32 = prove
 (`!n. HU32 (H32 n) = n MOD HANDLE32_MOD`,
  GEN_TAC THEN REWRITE_TAC[HU32; H32] THEN
  MATCH_MP_TAC (MESON[handle32_tybij] `(!r. r < HANDLE32_MOD ==> dest_handle32 (mk_handle32 r) = r)`) THEN
  MESON_TAC[DIVISION; HANDLE32_CONSTS]);;

let H32_HU32 = prove
 (`!h. H32 (HU32 h) = h`,
  GEN_TAC THEN REWRITE_TAC[H32; HU32] THEN
  SUBGOAL_THEN `dest_handle32 h MOD HANDLE32_MOD = dest_handle32 h` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN MESON_TAC[handle32_tybij];
    REWRITE_TAC[handle32_tybij]]);;

let H32_EQ_IFF = prove
 (`!a b. a = b <=> HU32 a = HU32 b`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    DISCH_TAC THEN ONCE_REWRITE_TAC[GSYM H32_HU32] THEN ASM_REWRITE_TAC[]]);;

let h32_decode = new_definition `h32_decode (w:word64) = H32 (U64 w)`;;
let h32_encode = new_definition `h32_encode (h:handle32) = W64 (HU32 h)`;;

let h32_narrow = new_definition
 `h32_narrow tag tier idx = H32 (tier * 2147483648 + tag * 67108864 + idx)`;;

let h32_wide = new_definition
 `h32_wide tier idx = H32 (tier * 2147483648 + 1073741824 + idx)`;;

let h32_is_wide = new_definition
 `h32_is_wide h <=> (HU32 h DIV 1073741824) MOD 2 = 1`;;

let h32_tag = new_definition
 `h32_tag h = if h32_is_wide h then 4 else (HU32 h DIV 67108864) MOD 16`;;

let h32_tier = new_definition
 `h32_tier h = HU32 h DIV 2147483648`;;

let h32_index = new_definition
 `h32_index h = if h32_is_wide h then HU32 h MOD 1073741824 else HU32 h MOD 67108864`;;

let h32_persistent = new_definition
 `h32_persistent h <=> h32_tier h = 0`;;

let H32_DECODE_ENCODE = prove
 (`!h. h32_decode (h32_encode h) = h`,
  GEN_TAC THEN REWRITE_TAC[H32_EQ_IFF; h32_decode; h32_encode; HU32_H32; U64_W64] THEN
  SUBGOAL_THEN `HU32 h < WORD64_MOD` (fun hl -> SIMP_TAC[MOD_LT; hl; HU32_LT]) THEN
  MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `HANDLE32_MOD` THEN
  REWRITE_TAC[HU32_LT; HANDLE32_CONSTS]);;

let H32_ENCODE_DECODE = prove
 (`!w. U64 w < HANDLE32_MOD ==> h32_encode (h32_decode w) = w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[W64_EQ_IFF; h32_encode; h32_decode; U64_W64; HU32_H32] THEN
  ASM_SIMP_TAC[MOD_LT; U64_LT]);;

let H32_DECODE_INJECTIVE = prove
 (`!x y. U64 x < HANDLE32_MOD /\ U64 y < HANDLE32_MOD /\ h32_decode x = h32_decode y ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC (AP_TERM `h32_encode` (ASSUME `h32_decode x = h32_decode y`)) THEN
  ASM_SIMP_TAC[H32_ENCODE_DECODE]);;

let NARROW_REM_LT = prove
 (`!g i. g < 16 /\ i < 67108864 ==> g * 67108864 + i < 1073741824`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `SUC g <= 16` ASSUME_TAC THENL [ASM_REWRITE_TAC[LE_SUC_LT]; ALL_TAC] THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `g * 67108864 + 67108864` THEN
  ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN
  SUBGOAL_THEN `g * 67108864 + 67108864 = SUC g * 67108864` SUBST1_TAC THENL
   [SIMP_TAC[MULT_CLAUSES; ADD_AC]; ALL_TAC] THEN
  SUBGOAL_THEN `1073741824 = 16 * 67108864` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[LE_REFL]);;

let NARROW_REM_LT2 = prove
 (`!g i. g < 16 /\ i < 67108864 ==> g * 67108864 + i < 2147483648`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `1073741824` THEN
  ASM_SIMP_TAC[NARROW_REM_LT] THEN CONV_TAC NUM_REDUCE_CONV);;

let BIT_LT_2_CASES = prove
 (`!t. t < 2 ==> t = 0 \/ t = 1`,
  GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `k:num` SUBST1_TAC) (SPEC `t:num` num_CASES) THENL
   [REWRITE_TAC[];
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `m:num` SUBST1_TAC) (SPEC `k:num` num_CASES) THENL
     [REWRITE_TAC[ONE];
      REWRITE_TAC[TWO; ONE; LT_SUC; LT]]]);;

let H32_NARROW_VALUE = prove
 (`!g t i. g < 16 /\ t < 2 /\ i < 67108864 ==>
           HU32 (h32_narrow g t i) = t * 2147483648 + g * 67108864 + i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[h32_narrow; HU32_H32] THEN
  MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[HANDLE32_MOD] THEN
  MP_TAC (MATCH_MP NARROW_REM_LT2 (CONJ (ASSUME `g < 16`) (ASSUME `i < 67108864`))) THEN
  DISJ_CASES_THEN SUBST1_TAC (MATCH_MP BIT_LT_2_CASES (ASSUME `t < 2`)) THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN DISCH_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2147483648` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    SUBGOAL_THEN `4294967296 = 2147483648 + 2147483648` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[LT_ADD_LCANCEL]]]);;

let H32_WIDE_VALUE = prove
 (`!t i. t < 2 /\ i < 1073741824 ==>
         HU32 (h32_wide t i) = t * 2147483648 + 1073741824 + i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[h32_wide; HU32_H32] THEN
  MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[HANDLE32_MOD] THEN
  DISJ_CASES_THEN SUBST1_TAC (MATCH_MP BIT_LT_2_CASES (ASSUME `t < 2`)) THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `1073741824 + 1073741824` THEN
    ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    SUBGOAL_THEN `4294967296 = 2147483648 + 1073741824 + 1073741824` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[LT_ADD_LCANCEL]]]);;

let H32_NARROW_UNPACK = prove
 (`!g t i. g < 16 /\ t < 2 /\ i < 67108864 ==>
           ~h32_is_wide (h32_narrow g t i) /\
           h32_tier (h32_narrow g t i) = t /\
           h32_tag (h32_narrow g t i) = g /\
           h32_index (h32_narrow g t i) = i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`g:num`; `t:num`; `i:num`] H32_NARROW_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~h32_is_wide (h32_narrow g t i)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[h32_is_wide] THEN
    SUBGOAL_THEN `(t * 2147483648 + g * 67108864 + i) DIV 1073741824 = t * 2` SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `g * 67108864 + i` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM MULT_ASSOC] THEN
        SUBGOAL_THEN `2 * 1073741824 = 2147483648` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; REFL_TAC];
        MATCH_MP_TAC NARROW_REM_LT THEN ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `(t * 2) MOD 2 = 0` (fun hm -> REWRITE_TAC[hm] THEN CONV_TAC NUM_REDUCE_CONV) THEN
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `t:num` THEN
      CONJ_TAC THENL [REWRITE_TAC[ADD_CLAUSES]; CONV_TAC NUM_REDUCE_CONV]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[h32_tier; h32_tag; h32_index] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `g * 67108864 + i` THEN
    ASM_SIMP_TAC[NARROW_REM_LT2];
    SUBGOAL_THEN `(t * 2147483648 + g * 67108864 + i) DIV 67108864 = t * 32 + g` SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[RIGHT_ADD_DISTRIB; GSYM MULT_ASSOC] THEN
      SUBGOAL_THEN `32 * 67108864 = 2147483648` SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[ADD_ASSOC]];
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `t * 2` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM MULT_ASSOC] THEN
      SUBGOAL_THEN `2 * 16 = 32` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; REFL_TAC]];
    MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `t * 32 + g` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RIGHT_ADD_DISTRIB; GSYM MULT_ASSOC] THEN
    SUBGOAL_THEN `32 * 67108864 = 2147483648` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[ADD_ASSOC]]]);;

let H32_WIDE_UNPACK = prove
 (`!t i. t < 2 /\ i < 1073741824 ==>
         h32_is_wide (h32_wide t i) /\
         h32_tier (h32_wide t i) = t /\
         h32_tag (h32_wide t i) = 4 /\
         h32_index (h32_wide t i) = i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`t:num`; `i:num`] H32_WIDE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `h32_is_wide (h32_wide t i)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[h32_is_wide] THEN
    SUBGOAL_THEN `(t * 2147483648 + 1073741824 + i) DIV 1073741824 = t * 2 + 1` SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES; GSYM MULT_ASSOC] THEN
      SUBGOAL_THEN `2 * 1073741824 = 2147483648` SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[ADD_ASSOC]];
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `t:num` THEN
      CONJ_TAC THENL [REFL_TAC; CONV_TAC NUM_REDUCE_CONV]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[h32_tier; h32_tag; h32_index] THEN CONJ_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `1073741824 + i` THEN CONJ_TAC THENL
     [REFL_TAC;
      SUBGOAL_THEN `2147483648 = 1073741824 + 1073741824` SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[LT_ADD_LCANCEL]]];
    MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `t * 2 + 1` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES; GSYM MULT_ASSOC] THEN
    SUBGOAL_THEN `2 * 1073741824 = 2147483648` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[ADD_ASSOC]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: Arena record schema and address injectivity (`AguaLArenaSchema.v`)*)
(* ------------------------------------------------------------------------- *)
let arena_schema_INDUCT, arena_schema_RECURSION = define_type
  "arena_schema = MK_schema num num word64 word64 handle32 bool";;

let sch_rec_arr = new_recursive_definition arena_schema_RECURSION `sch_rec_arr (MK_schema r s w c t wd) = r`;;
let sch_slot_arr = new_recursive_definition arena_schema_RECURSION `sch_slot_arr (MK_schema r s w c t wd) = s`;;
let sch_width   = new_recursive_definition arena_schema_RECURSION `sch_width   (MK_schema r s w c t wd) = w`;;
let sch_cnt_adr = new_recursive_definition arena_schema_RECURSION `sch_cnt_adr (MK_schema r s w c t wd) = c`;;
let sch_tag     = new_recursive_definition arena_schema_RECURSION `sch_tag     (MK_schema r s w c t wd) = t`;;
let sch_wide    = new_recursive_definition arena_schema_RECURSION `sch_wide    (MK_schema r s w c t wd) = wd`;;

let sch_node_cap = new_definition
 `sch_node_cap s = if sch_wide s then 1073741824 else 67108864`;;

let sch_make_handle = new_definition
 `sch_make_handle s t i =
    if sch_wide s then h32_encode (h32_wide (U64 t) (U64 i))
    else h32_encode (h32_narrow (HU32 (sch_tag s)) (U64 t) (U64 i))`;;

let sch_address = new_definition
 `sch_address s i f = w64_add (w64_mul i (sch_width s)) f`;;

let sch_field = new_definition
 `sch_field s m t i f = l_read_word m (l_tierA (sch_rec_arr s) t) (sch_address s i f)`;;

let sch_count = new_definition
 `sch_count s m t = l_read_word m (l_tier0 1) (w64_add (sch_cnt_adr s) t)`;;

let schema_wf = new_definition
 `schema_wf s <=>
    U64 (sch_width s) <= 256 /\
    2 <= U64 (sch_cnt_adr s) /\ U64 (sch_cnt_adr s) < HANDLE32_MOD /\
    ~(sch_rec_arr s = sch_slot_arr s) /\
    ~(sch_rec_arr s = 1) /\
    ~(sch_slot_arr s = 1) /\
    HU32 (sch_tag s) < 16 /\
    ~(sch_cnt_adr s = W64 62) /\ ~(w64_add (sch_cnt_adr s) (W64 1) = W64 62) /\
    ~(sch_cnt_adr s = W64 1) /\ ~(w64_add (sch_cnt_adr s) (W64 1) = W64 1)`;;

let SCHEMA_ADDRESS_VALUE = prove
 (`!s i f. schema_wf s /\ U64 i < 1073741824 /\ U64 f < U64 (sch_width s) ==>
           U64 (sch_address s i f) = U64 i * U64 (sch_width s) + U64 f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[schema_wf; sch_address; w64_add; w64_mul; U64_W64] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `U64 i * U64 (sch_width s) <= 1073741824 * 256` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN ASM_SIMP_TAC[LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `U64 i * U64 (sch_width s) < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `1073741824 * 256` THEN
    ASM_REWRITE_TAC[HANDLE32_CONSTS]; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `1073741824 * 256 + 256` THEN
  REWRITE_TAC[HANDLE32_CONSTS] THEN MATCH_MP_TAC LE_ADD2 THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `U64 (sch_width s)` THEN
  ASM_SIMP_TAC[LT_IMP_LE]);;

let SCHEMA_ADDRESS_INJECTIVE = prove
 (`!s i f j g.
     schema_wf s /\
     U64 i < 1073741824 /\ U64 f < U64 (sch_width s) /\
     U64 j < 1073741824 /\ U64 g < U64 (sch_width s) /\
     sch_address s i f = sch_address s j g ==>
     i = j /\ f = g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (AP_TERM `U64` (ASSUME `sch_address s i f = sch_address s j g`)) THEN
  ASM_SIMP_TAC[SCHEMA_ADDRESS_VALUE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(U64 i * U64 (sch_width s) + U64 f) DIV U64 (sch_width s) = U64 i` ASSUME_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `U64 f` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(U64 j * U64 (sch_width s) + U64 g) DIV U64 (sch_width s) = U64 j` ASSUME_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `U64 g` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `U64 i = U64 j` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THEN REWRITE_TAC[W64_EQ_IFF] THENL
   [FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN `U64 i * U64 (sch_width s) + U64 f = U64 i * U64 (sch_width s) + U64 g` MP_TAC THENL
     [ASM_MESON_TAC[]; REWRITE_TAC[EQ_ADD_LCANCEL]]]);;

let SCHEMA_HANDLE_FIT = prove
 (`!s t i. schema_wf s /\ U64 t < 2 /\ U64 i < sch_node_cap s ==>
           U64 (sch_make_handle s t i) < HANDLE32_MOD`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sch_make_handle] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[h32_encode; U64_W64] THENL
   [SUBGOAL_THEN `HU32 (h32_wide (U64 t) (U64 i)) < WORD64_MOD` (fun h1 ->
      SIMP_TAC[MOD_LT; h1; HU32_LT]) THEN
    MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `HANDLE32_MOD` THEN
    REWRITE_TAC[HU32_LT; HANDLE32_CONSTS];
    SUBGOAL_THEN `HU32 (h32_narrow (HU32 (sch_tag s)) (U64 t) (U64 i)) < WORD64_MOD` (fun h2 ->
      SIMP_TAC[MOD_LT; h2; HU32_LT]) THEN
    MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `HANDLE32_MOD` THEN
    REWRITE_TAC[HU32_LT; HANDLE32_CONSTS]]);;

let agua_arena_schema_theorems = [
  "HU32_LT", HU32_LT;
  "HU32_H32", HU32_H32;
  "H32_HU32", H32_HU32;
  "H32_DECODE_ENCODE", H32_DECODE_ENCODE;
  "H32_ENCODE_DECODE", H32_ENCODE_DECODE;
  "H32_DECODE_INJECTIVE", H32_DECODE_INJECTIVE;
  "H32_NARROW_VALUE", H32_NARROW_VALUE;
  "H32_WIDE_VALUE", H32_WIDE_VALUE;
  "H32_NARROW_UNPACK", H32_NARROW_UNPACK;
  "H32_WIDE_UNPACK", H32_WIDE_UNPACK;
  "SCHEMA_ADDRESS_VALUE", SCHEMA_ADDRESS_VALUE;
  "SCHEMA_ADDRESS_INJECTIVE", SCHEMA_ADDRESS_INJECTIVE;
  "SCHEMA_HANDLE_FIT", SCHEMA_HANDLE_FIT];;

let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Nonclosed agua_arena_schema theorem: " ^ name);
    Printf.printf "[AGUA ARENA SCHEMA VERIFIED] %s\n%!" name)
    agua_arena_schema_theorems;;
