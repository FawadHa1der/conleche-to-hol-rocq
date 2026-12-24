(* ========================================================================= *)
(* agua_arena_pool.ml: Faithful HOL Light port of `AguaLArenaPool.v` and     *)
(* `AguaLArenaPoolAddress.v` (`ConAgua/Arena/Pool.lean`) over genuine        *)
(* fixed-width `word64` and `l_mem` (`x64_words.ml`, `agua_l_syntax.ml`).    *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel (`arith.ml` +   *)
(* `calc_num.ml`), zero extra axioms, zero cheats.                           *)
(* ========================================================================= *)
open X64_words;;
open X64_compiler_bin;;
open Agua_l_syntax;;

let POOL_SLICE_BASE = new_definition `POOL_SLICE_BASE = 1099511627776`;;
let POOL_SLICE_MASK = new_definition `POOL_SLICE_MASK = 1099511627775`;;
let POOL_CAP_SMALL  = new_definition `POOL_CAP_SMALL  = 2199023255551`;;
let SCRATCH_POOL_BASE = new_definition `SCRATCH_POOL_BASE = W64 POOL_SLICE_BASE`;;

let l_read_word = new_definition
 `l_read_word m a i = l_get_d (W64 0) (l_words m a) (U64 i)`;;

let pool_top = new_definition
 `pool_top m = l_read_word m (l_tier0 1) (W64 0)`;;

let pool_saved_top = new_definition
 `pool_saved_top m = l_read_word m (l_tier0 62) (W64 0)`;;

let pool_tier = new_definition
 `pool_tier x = eval_l_bin BShr x (W64 40)`;;

let pool_index = new_definition
 `pool_index x = eval_l_bin BAnd x (W64 POOL_SLICE_MASK)`;;

let pool_read = new_definition
 `pool_read m x = l_read_word m (l_tierA 0 (pool_tier x)) (pool_index x)`;;

let pool_store = new_definition
 `pool_store m x v = l_set64 m (l_tierA 0 (pool_tier x)) (pool_index x) v`;;

let pool_small = new_definition
 `pool_small m <=>
    LENGTH (l_words m (l_tier0 0)) < POOL_SLICE_BASE /\
    LENGTH (l_words m (MK_tiered 0 T)) < POOL_SLICE_BASE`;;

let pool_capacity = new_definition
 `pool_capacity m =
    if LENGTH (l_words m (l_tier0 0)) < POOL_SLICE_BASE /\
       LENGTH (l_words m (MK_tiered 0 T)) < POOL_SLICE_BASE
    then POOL_CAP_SMALL
    else WORD64_MOD`;;

let pool_ok = new_definition
 `pool_ok m <=>
    0 < LENGTH (l_words m (l_tier0 1)) /\
    pool_capacity m < WORD64_HALF /\
    U64 (pool_top m) <= pool_capacity m /\
    (U64 (pool_top m) < POOL_SLICE_BASE \/
     U64 (pool_saved_top m) <= LENGTH (l_words m (l_tier0 0))) /\
    U64 (pool_index (pool_top m)) <= LENGTH (l_words m (l_tierA 0 (pool_tier (pool_top m))))`;;

(* ------------------------------------------------------------------------- *)
(* Part 1: General bitwise masking theorem for `bit_op_n`                    *)
(* ------------------------------------------------------------------------- *)
let NUM_TWO_NZ = prove (`~(2 = 0)`, CONV_TAC NUM_REDUCE_CONV);;
let ZERO_DIV_2 = prove (`0 DIV 2 = 0`, CONV_TAC NUM_REDUCE_CONV);;
let ODD_TWO_F  = prove (`ODD 2 <=> F`, CONV_TAC NUM_REDUCE_CONV);;
let ONE_SUB_ONE = prove (`1 - 1 = 0`, CONV_TAC NUM_REDUCE_CONV);;

let BIT_OP_AND_0_R = prove
 (`!n a. bit_op_n n (/\) a 0 = 0`,
  INDUCT_TAC THEN REWRITE_TAC[bit_op_n; ODD; ZERO_DIV_2] THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES]);;

let TWO_EXP_POS = prove
 (`!n. 0 < 2 EXP n`,
  INDUCT_TAC THEN REWRITE_TAC[EXP] THENL
   [CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[MULT_2; ADD_CLAUSES] THEN
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP n` THEN
    ASM_REWRITE_TAC[LE_ADD]]);;

let TWO_EXP_NZ = prove
 (`!n. ~(2 EXP n = 0)`,
  GEN_TAC THEN REWRITE_TAC[GSYM LT_NZ; TWO_EXP_POS]);;

let TWO_EXP_SUC_PRED = prove
 (`!n. 2 EXP (SUC n) - 1 = SUC (2 * (2 EXP n - 1))`,
  GEN_TAC THEN MP_TAC (REWRITE_RULE[LT_EXISTS; ADD_CLAUSES] (SPEC `n:num` TWO_EXP_POS)) THEN
  DISCH_THEN (X_CHOOSE_THEN `k:num` (fun hk -> REWRITE_TAC[EXP; hk])) THEN
  REWRITE_TAC[MULT_2; ADD_CLAUSES; SUC_SUB1]);;

let ODD_TWO_EXP_MINUS_1 = prove
 (`!n. ODD (2 EXP (SUC n) - 1) <=> T`,
  GEN_TAC THEN REWRITE_TAC[TWO_EXP_SUC_PRED; ODD; ODD_MULT; ODD_TWO_F]);;

let DIV2_TWO_EXP_MINUS_1 = prove
 (`!n. (2 EXP (SUC n) - 1) DIV 2 = 2 EXP n - 1`,
  GEN_TAC THEN REWRITE_TAC[TWO_EXP_SUC_PRED] THEN
  MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `1` THEN
  CONJ_TAC THENL
   [SIMP_TAC[ADD1; MULT_AC];
    CONV_TAC NUM_REDUCE_CONV]);;

let MOD_2_ODD = prove
 (`!a. a MOD 2 = if ODD a then 1 else 0`,
  GEN_TAC THEN
  DISJ_CASES_THEN (STRIP_ASSUME_TAC o REWRITE_RULE[EVEN_EXISTS; ODD_EXISTS]) (SPEC `a:num` EVEN_OR_ODD) THENL
   [ASM_REWRITE_TAC[ODD_MULT; ODD_TWO_F] THEN
    MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `m:num` THEN
    CONJ_TAC THENL [SIMP_TAC[ADD_CLAUSES; MULT_AC]; CONV_TAC NUM_REDUCE_CONV];
    ASM_REWRITE_TAC[ODD; ODD_MULT; ODD_TWO_F] THEN
    MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `m:num` THEN
    CONJ_TAC THENL [SIMP_TAC[ADD1; MULT_AC]; CONV_TAC NUM_REDUCE_CONV]]);;

let MOD_TWO_MULT = prove
 (`!a m. ~(m = 0) ==> (if ODD a then 1 else 0) + 2 * ((a DIV 2) MOD m) = a MOD (2 * m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`a:num`; `2`] DIVISION) THEN
  MP_TAC (SPECL [`a DIV 2`; `m:num`] DIVISION) THEN
  ASM_REWRITE_TAC[NUM_TWO_NZ; MOD_2_ODD] THEN REPEAT STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ THEN
  EXISTS_TAC `(a DIV 2) DIV m` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ASSUME `a = (a DIV 2) * 2 + (if ODD a then 1 else 0)`] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV) [ASSUME `a DIV 2 = (a DIV 2) DIV m * m + (a DIV 2) MOD m`] THEN
    SIMP_TAC[RIGHT_ADD_DISTRIB; LEFT_ADD_DISTRIB; MULT_AC; ADD_AC];
    SUBGOAL_THEN `2 * ((a DIV 2) MOD m) + 2 <= 2 * m` ASSUME_TAC THENL
     [MP_TAC (REWRITE_RULE[LT_EXISTS] (ASSUME `(a DIV 2) MOD m < m`)) THEN
      DISCH_THEN (X_CHOOSE_THEN `d:num` (fun hd -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [hd])) THEN
      REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES; ADD_CLAUSES; LE_ADD_LCANCEL] THEN
      REWRITE_TAC[GSYM ADD_ASSOC; LE_ADDR; LE_ADD];
      ALL_TAC] THEN
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 * ((a DIV 2) MOD m) + 2` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN REWRITE_TAC[LT_ADD_LCANCEL] THEN
    COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV]);;

let BIT_OP_AND_MASK_MOD = prove
 (`!n k a. bit_op_n (n + k) (/\) a (2 EXP n - 1) = a MOD (2 EXP n)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[EXP; ONE_SUB_ONE; BIT_OP_AND_0_R; MOD_1];
    REWRITE_TAC[ADD_CLAUSES; bit_op_n; ODD_TWO_EXP_MINUS_1; DIV2_TWO_EXP_MINUS_1] THEN
    ASM_REWRITE_TAC[EXP] THEN
    MATCH_MP_TAC MOD_TWO_MULT THEN MATCH_ACCEPT_TAC TWO_EXP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: Exact 40-bit pool index and 24-bit tier geometry                  *)
(* ------------------------------------------------------------------------- *)
let POOL_SLICE_BASE_EXP = prove
 (`POOL_SLICE_BASE = 2 EXP 40`,
  REWRITE_TAC[POOL_SLICE_BASE] THEN CONV_TAC NUM_REDUCE_CONV);;

let POOL_SLICE_BASE_LT = prove
 (`POOL_SLICE_BASE < WORD64_MOD`,
  REWRITE_TAC[POOL_SLICE_BASE; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let POOL_CAP_SMALL_LT = prove
 (`POOL_CAP_SMALL < WORD64_HALF`,
  REWRITE_TAC[POOL_CAP_SMALL; WORD64_HALF] THEN CONV_TAC NUM_REDUCE_CONV);;

let POOL_SLICE_BASE_NZ = prove
 (`~(POOL_SLICE_BASE = 0)`,
  REWRITE_TAC[POOL_SLICE_BASE] THEN CONV_TAC NUM_REDUCE_CONV);;

let WORD64_MOD_POOL = prove
 (`WORD64_MOD = 16777216 * POOL_SLICE_BASE`,
  REWRITE_TAC[POOL_SLICE_BASE; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let POOL_SLICE_BASE_POS = prove
 (`0 < POOL_SLICE_BASE`,
  REWRITE_TAC[POOL_SLICE_BASE] THEN CONV_TAC NUM_REDUCE_CONV);;

let POOL_INDEX_UNSIGNED = prove
 (`!x. U64 (pool_index x) = U64 x MOD POOL_SLICE_BASE`,
  GEN_TAC THEN REWRITE_TAC[pool_index; eval_l_bin; w64_and; U64_W64] THEN
  SUBGOAL_THEN `POOL_SLICE_MASK MOD WORD64_MOD = 2 EXP 40 - 1` SUBST1_TAC THENL
   [REWRITE_TAC[POOL_SLICE_MASK; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `64 = 40 + 24` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[BIT_OP_AND_MASK_MOD; GSYM POOL_SLICE_BASE_EXP] THEN
  MATCH_MP_TAC MOD_LT THEN MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `POOL_SLICE_BASE` THEN
  REWRITE_TAC[POOL_SLICE_BASE_LT] THEN
  MESON_TAC[DIVISION; POOL_SLICE_BASE_NZ]);;

let POOL_INDEX_BOUND = prove
 (`!x. U64 (pool_index x) < POOL_SLICE_BASE`,
  GEN_TAC THEN REWRITE_TAC[POOL_INDEX_UNSIGNED] THEN
  MESON_TAC[DIVISION; POOL_SLICE_BASE_NZ]);;

let POOL_TIER_UNSIGNED = prove
 (`!x. U64 (pool_tier x) = U64 x DIV POOL_SLICE_BASE`,
  GEN_TAC THEN REWRITE_TAC[pool_tier; eval_l_bin; w64_shr; U64_W64] THEN
  SUBGOAL_THEN `(40 MOD WORD64_MOD) MOD 64 = 40` SUBST1_TAC THENL
   [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[GSYM POOL_SLICE_BASE_EXP] THEN
  MATCH_MP_TAC MOD_LT THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `U64 x` THEN
  REWRITE_TAC[U64_LT; DIV_LE]);;

let POOL_ZERO_INDEX = prove
 (`pool_index (W64 0) = W64 0`,
  REWRITE_TAC[W64_EQ_IFF; POOL_INDEX_UNSIGNED; U64_W64; MOD_0]);;

let POOL_ZERO_TIER = prove
 (`pool_tier (W64 0) = W64 0`,
  REWRITE_TAC[W64_EQ_IFF; POOL_TIER_UNSIGNED; U64_W64; MOD_0; DIV_0]);;

let SCRATCH_POOL_LOW_IFF = prove
 (`!x. pool_tier x = W64 0 <=> U64 x < POOL_SLICE_BASE`,
  GEN_TAC THEN REWRITE_TAC[W64_EQ_IFF; POOL_TIER_UNSIGNED; U64_W64; MOD_0] THEN
  MP_TAC (SPECL [`U64 x`; `POOL_SLICE_BASE`] DIVISION) THEN
  REWRITE_TAC[POOL_SLICE_BASE_NZ] THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC (REWRITE_RULE[ASSUME `U64 x DIV POOL_SLICE_BASE = 0`; MULT_CLAUSES; ADD_CLAUSES]
      (ASSUME `U64 x = U64 x DIV POOL_SLICE_BASE * POOL_SLICE_BASE + U64 x MOD POOL_SLICE_BASE`)) THEN
    DISCH_THEN (fun hx -> SUBST1_TAC hx THEN ACCEPT_TAC (ASSUME `U64 x MOD POOL_SLICE_BASE < POOL_SLICE_BASE`));
    DISCH_TAC THEN MATCH_MP_TAC DIV_LT THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: Same-slice resolved addition laws (`AguaLArenaPoolAddress.v`)     *)
(* ------------------------------------------------------------------------- *)
let POOL_SLICE_ADD_UNSIGNED = prove
 (`!x i. U64 (pool_index x) + U64 i < POOL_SLICE_BASE ==> U64 (w64_add x i) = U64 x + U64 i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[POOL_INDEX_UNSIGNED; w64_add; U64_W64] THEN DISCH_TAC THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC (SPECL [`U64 x`; `POOL_SLICE_BASE`] DIVISION) THEN
  REWRITE_TAC[POOL_SLICE_BASE_NZ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `U64 x DIV POOL_SLICE_BASE * POOL_SLICE_BASE < 16777216 * POOL_SLICE_BASE` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `U64 x` THEN
    REWRITE_TAC[GSYM WORD64_MOD_POOL; U64_LT] THEN
    GEN_REWRITE_TAC RAND_CONV [ASSUME `U64 x = U64 x DIV POOL_SLICE_BASE * POOL_SLICE_BASE + U64 x MOD POOL_SLICE_BASE`] THEN
    REWRITE_TAC[LE_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `U64 x DIV POOL_SLICE_BASE < 16777216` ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN REWRITE_TAC[LT_MULT_RCANCEL; POOL_SLICE_BASE_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `SUC (U64 x DIV POOL_SLICE_BASE) <= 16777216` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LE_SUC_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `U64 x DIV POOL_SLICE_BASE * POOL_SLICE_BASE + POOL_SLICE_BASE <= WORD64_MOD` ASSUME_TAC THENL
   [REWRITE_TAC[WORD64_MOD_POOL] THEN
    SUBGOAL_THEN `U64 x DIV POOL_SLICE_BASE * POOL_SLICE_BASE + POOL_SLICE_BASE =
                  SUC (U64 x DIV POOL_SLICE_BASE) * POOL_SLICE_BASE` SUBST1_TAC THENL
     [SIMP_TAC[MULT_CLAUSES; ADD_AC];
      MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[LE_REFL]];
    ALL_TAC] THEN
  MATCH_MP_TAC LTE_TRANS THEN
  EXISTS_TAC `U64 x DIV POOL_SLICE_BASE * POOL_SLICE_BASE + POOL_SLICE_BASE` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `U64 x + U64 i = U64 x DIV POOL_SLICE_BASE * POOL_SLICE_BASE + (U64 x MOD POOL_SLICE_BASE + U64 i)` SUBST1_TAC THENL
   [REWRITE_TAC[ADD_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ACCEPT_TAC (ASSUME `U64 x = U64 x DIV POOL_SLICE_BASE * POOL_SLICE_BASE + U64 x MOD POOL_SLICE_BASE`);
    ASM_REWRITE_TAC[LT_ADD_LCANCEL]]);;

let POOL_SLICE_TIER = prove
 (`!x i. U64 (pool_index x) + U64 i < POOL_SLICE_BASE ==> pool_tier (w64_add x i) = pool_tier x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[W64_EQ_IFF; POOL_TIER_UNSIGNED] THEN
  ASM_SIMP_TAC[POOL_SLICE_ADD_UNSIGNED] THEN
  MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `U64 x MOD POOL_SLICE_BASE + U64 i` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ADD_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MESON_TAC[DIVISION; POOL_SLICE_BASE_NZ];
    ASM_MESON_TAC[POOL_INDEX_UNSIGNED]]);;

let POOL_SLICE_INDEX = prove
 (`!x i. U64 (pool_index x) + U64 i < POOL_SLICE_BASE ==>
         pool_index (w64_add x i) = w64_add (pool_index x) i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[W64_EQ_IFF; POOL_INDEX_UNSIGNED] THEN
  ASM_SIMP_TAC[POOL_SLICE_ADD_UNSIGNED] THEN
  REWRITE_TAC[w64_add; U64_W64; POOL_INDEX_UNSIGNED] THEN
  SUBGOAL_THEN `(U64 x MOD POOL_SLICE_BASE + U64 i) MOD WORD64_MOD = U64 x MOD POOL_SLICE_BASE + U64 i` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `POOL_SLICE_BASE` THEN
    ASM_REWRITE_TAC[GSYM POOL_INDEX_UNSIGNED; POOL_SLICE_BASE_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `U64 x DIV POOL_SLICE_BASE` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ADD_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MESON_TAC[DIVISION; POOL_SLICE_BASE_NZ];
    ASM_MESON_TAC[POOL_INDEX_UNSIGNED]]);;

let POOL_READ_RESOLVED = prove
 (`!m x i. U64 (pool_index x) + U64 i < POOL_SLICE_BASE ==>
           pool_read m (w64_add x i) = l_read_word m (l_tierA 0 (pool_tier x)) (w64_add (pool_index x) i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[pool_read] THEN
  ASM_SIMP_TAC[POOL_SLICE_TIER; POOL_SLICE_INDEX]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: PoolOK and store/read frame laws (`AguaLArenaPool.v`)             *)
(* ------------------------------------------------------------------------- *)
let POOL_CAPACITY_SMALL = prove
 (`!m. pool_small m ==> pool_capacity m = POOL_CAP_SMALL`,
  GEN_TAC THEN REWRITE_TAC[pool_small; pool_capacity] THEN
  DISCH_THEN (fun th -> REWRITE_TAC[th]));;

let POOL_ZERO = prove
 (`!m. pool_small m /\ 0 < LENGTH (l_words m (l_tier0 1)) /\ pool_top m = W64 0 ==> pool_ok m`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[pool_ok] THEN
  ASM_SIMP_TAC[POOL_CAPACITY_SMALL; POOL_ZERO_INDEX; POOL_ZERO_TIER; U64_W64; MOD_0;
               POOL_CAP_SMALL_LT; POOL_SLICE_BASE_POS; LE_0]);;

let L_GET_N_SET_N_EQ = prove
 (`!xs i v. i < LENGTH xs ==> l_get_n (l_set_n xs i v) i = SOME v`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH; LT]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `k:num` SUBST1_TAC) (SPEC `i:num` num_CASES) THENL
   [REWRITE_TAC[l_set_n; l_get_n];
    REWRITE_TAC[LENGTH; l_set_n; l_get_n; NOT_SUC; SUC_SUB1; LT_SUC] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[]]);;

let L_GET_N_SET_N_NE = prove
 (`!xs i j v. ~(i = j) ==> l_get_n (l_set_n xs i v) j = l_get_n xs j`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[l_set_n; l_get_n] THEN
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `p:num` SUBST1_TAC) (SPEC `i:num` num_CASES) THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `q:num` SUBST1_TAC) (SPEC `j:num` num_CASES) THEN
  REWRITE_TAC[l_set_n; l_get_n; NOT_SUC; SUC_SUB1; SUC_INJ] THEN
  TRY (DISCH_TAC THEN ASM_SIMP_TAC[]));;

let L_LENGTH_SET_N = prove
 (`!xs i v. LENGTH (l_set_n xs i v) = LENGTH xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[l_set_n; LENGTH] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH]);;

let POOL_STORE_READ_EQ = prove
 (`!m x v. U64 (pool_index x) < LENGTH (l_words m (l_tierA 0 (pool_tier x))) ==>
           pool_read (pool_store m x v) x = v`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[pool_read; pool_store; l_read_word; l_set64; l_words; l_get_d] THEN
  ASM_SIMP_TAC[L_GET_N_SET_N_EQ]);;

let POOL_STORE_READ_NE = prove
 (`!m x y v. ~(pool_index x = pool_index y) \/ ~(l_tierA 0 (pool_tier x) = l_tierA 0 (pool_tier y)) ==>
             pool_read (pool_store m x v) y = pool_read m y`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[pool_read; pool_store; l_read_word; l_set64; l_words; l_get_d] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(U64 (pool_index x) = U64 (pool_index y))` (fun h -> SIMP_TAC[L_GET_N_SET_N_NE; h]) THEN
    ASM_REWRITE_TAC[GSYM W64_EQ_IFF];
    ASM_MESON_TAC[]]);;

let POOL_STORE_SIZES = prove
 (`!m x v a. LENGTH (l_words (pool_store m x v) a) = LENGTH (l_words m a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pool_store; l_set64; l_words] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[L_LENGTH_SET_N]);;

let agua_arena_pool_theorems = [
  "BIT_OP_AND_MASK_MOD", BIT_OP_AND_MASK_MOD;
  "POOL_INDEX_UNSIGNED", POOL_INDEX_UNSIGNED;
  "POOL_INDEX_BOUND", POOL_INDEX_BOUND;
  "POOL_TIER_UNSIGNED", POOL_TIER_UNSIGNED;
  "POOL_ZERO_INDEX", POOL_ZERO_INDEX;
  "POOL_ZERO_TIER", POOL_ZERO_TIER;
  "SCRATCH_POOL_LOW_IFF", SCRATCH_POOL_LOW_IFF;
  "POOL_SLICE_ADD_UNSIGNED", POOL_SLICE_ADD_UNSIGNED;
  "POOL_SLICE_TIER", POOL_SLICE_TIER;
  "POOL_SLICE_INDEX", POOL_SLICE_INDEX;
  "POOL_READ_RESOLVED", POOL_READ_RESOLVED;
  "POOL_CAPACITY_SMALL", POOL_CAPACITY_SMALL;
  "POOL_ZERO", POOL_ZERO;
  "POOL_STORE_READ_EQ", POOL_STORE_READ_EQ;
  "POOL_STORE_READ_NE", POOL_STORE_READ_NE;
  "POOL_STORE_SIZES", POOL_STORE_SIZES];;

let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Nonclosed agua_arena_pool theorem: " ^ name);
    Printf.printf "[AGUA ARENA POOL VERIFIED] %s\n%!" name)
    agua_arena_pool_theorems;;
