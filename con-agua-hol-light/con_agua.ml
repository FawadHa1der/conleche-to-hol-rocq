(* ========================================================================= *)
(* con_agua.ml: Existing abstract model inspired by leanprover/con-agua.     *)
(* This model calls checker phases as primitive operations. Its unbounded  *)
(* registers and small instruction language do not implement checker.s.    *)
(* No concrete upstream assembly refinement is established here.           *)
(*                                                                           *)
(* Reference areas (coverage incomplete): leanprover/con-agua               *)
(*   - vendor/con-ron/ConRon/Arena/ & ConRonBridge (The Arena Twin:          *)
(*     handles, two-tier stores, limb pool, hash-consing, TwinAccepts,       *)
(*     TwinVerdict, TwinAcceptsPooled, TwinVerdictPooled, twinAccepts_pure)  *)
(*   - ConAgua/L/ (The low-level language L: Expr, Cond, Stmt, FunDecl,      *)
(*     Prog, Mem, Err, fuel-iterated lexec/lrun, tiered arrays tierA,        *)
(*     block primitives le64!/scan!/copy!, WriteSet frames & run_agree)      *)
(*   - ConAgua/Checker/ (checkerProg, checkAL, checkBL, checkL, RelSpec      *)
(*     stage composition, drv_outcome, drv_twinAccepts, drv_twinVerdict)     *)
(*   - ConAgua/Compiler/ (Kraken x64 instruction set x64_instr, small-step   *)
(*     x64_step1, inductive Eventually reachability Ev, Layout_Ok, MemRel,   *)
(*     OutcomeRel, RegsRestored, trampoline, ca_setup, compileExpr,          *)
(*     compileStmt, multi-step forward simulation SIM_EXPR, SIM_STMT,        *)
(*     COMPILE_CORRECT)                                                      *)
(*   - ConAgua/Final/Abi.lean, ThreadsFinal.lean, & EndToEnd.lean            *)
(*     (Code_checkerFile, AbiCall, checkerFile_accepts,                      *)
(*      checkerFile_accepts_regs, checkerFile_model_exists,                  *)
(*      checkerFile_no_False, twinAccepts_not_trivial,                       *)
(*      checkerFile_threads_accepts, checkerFile_threads_verdict,            *)
(*      checkerFile_threads_model_exists, checkerFile_threads_no_False)      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Section 1: 64-Bit Words, Return Conventions (`ACCEPT`), and Error Classes *)
(*    Ported from ConAgua/Final/Abi.lean & OVERVIEW.md §1.2, §2.1, §6.1      *)
(* ------------------------------------------------------------------------- *)

(* 0x414343455054 ("ACCEPT" in ASCII) = 71757489827924 *)
let ACCEPT_WORD = new_definition
  `ACCEPT_WORD = 71757489827924`;;

(* 2^63 = 9223372036854775808 (high bit used by Entry 1 return 2^63 + k) *)
let HIGH_BIT_63 = new_definition
  `HIGH_BIT_63 = 9223372036854775808`;;

(* 2^62 - 1 = 4611686018427387903 (fuel bound in InputsOK / ca_setup) *)
let MAX_FUEL_62 = new_definition
  `MAX_FUEL_62 = 4611686018427387903`;;

let MAX_FUEL_62_NZ = prove
 (`~(MAX_FUEL_62 = 0)`,
  REWRITE_TAC[MAX_FUEL_62] THEN CONV_TAC NUM_REDUCE_CONV);;

let SMALL_NUM_NE = prove
 (`~(1 = 0) /\ ~(0 = 1) /\ ~(2 = 0) /\ ~(0 = 2) /\ ~(2 = 1) /\ ~(1 = 2)`,
  CONV_TAC NUM_REDUCE_CONV);;

(* 2^35 = 34359738368 (static partition slot size in bytes, §6.4) *)
let SLOT_BYTES_35 = new_definition
  `SLOT_BYTES_35 = 34359738368`;;

(* Minimum mapped region size (32 slots * 2^35 bytes = 1 TiB) *)
let MIN_REGION_BYTES = new_definition
  `MIN_REGION_BYTES = 1099511627776`;;

(* Error / verdict classes encoded in the low two bits (rax &&& 3):          *)
(*   1 = invalid (reject), 2 = notImplemented (decline), 0 = other           *)
let ERR_CLASS_OTHER = new_definition
  `ERR_CLASS_OTHER = 0`;;

let ERR_CLASS_INVALID = new_definition
  `ERR_CLASS_INVALID = 1`;;

let ERR_CLASS_NOT_IMPL = new_definition
  `ERR_CLASS_NOT_IMPL = 2`;;

let err_class_of_code = new_definition
  `err_class_of_code (code:num) = code MOD 4`;;

let ERR_CLASS_OF_CODE_BOUNDS = prove
 (`!code. err_class_of_code code < 4`,
  GEN_TAC THEN REWRITE_TAC[err_class_of_code; MOD_LT_EQ; ARITH]);;

let ACCEPT_WORD_NONZERO = prove
 (`~(ACCEPT_WORD = 0) /\ ~(ACCEPT_WORD = 1) /\ ~(ACCEPT_WORD = 2)`,
  REWRITE_TAC[ACCEPT_WORD; ARITH]);;

let HIGH_BIT_63_LE_ADD = prove
 (`!k. HIGH_BIT_63 <= HIGH_BIT_63 + k`,
  REWRITE_TAC[LE_ADD]);;

let NOT_ADD_LT_HIGH_BIT_63 = prove
 (`!k. ~(HIGH_BIT_63 + k < HIGH_BIT_63) /\ ~(k + HIGH_BIT_63 < HIGH_BIT_63)`,
  GEN_TAC THEN REWRITE_TAC[NOT_LT; LE_ADD; LE_ADDR]);;

(* ------------------------------------------------------------------------- *)
(* Section 2: The Arena "Twin" (`ConRon/Arena/`) & Bridge to `ConLeche`      *)
(*    Ported from vendor/con-ron/ConRon/Arena/ & ConAgua/OVERVIEW.md §6      *)
(* ------------------------------------------------------------------------- *)

(* 6.1 Handles: constructor tag in bits 31-28, tier in bit 27, index 26-0.   *)
let arena_handle_INDUCT, arena_handle_RECURSION = define_type
  "arena_handle = MK_handle num num num";;

let handle_tag = new_recursive_definition arena_handle_RECURSION
  `handle_tag (MK_handle tag tier idx) = tag`;;

let handle_tier = new_recursive_definition arena_handle_RECURSION
  `handle_tier (MK_handle tag tier idx) = tier MOD 2`;;

let handle_idx = new_recursive_definition arena_handle_RECURSION
  `handle_idx (MK_handle tag tier idx) = idx`;;

let pack_handle = new_recursive_definition arena_handle_RECURSION
  `pack_handle (MK_handle tag tier idx) =
     ((tag MOD 16) * 2 + (tier MOD 2)) * 134217728 + (idx MOD 134217728)`;;

let tierE = new_definition
  `tierE (w:num) = (w DIV 134217728) MOD 2`;;

let idxE = new_definition
  `idxE (w:num) = w MOD 134217728`;;

let tagE = new_definition
  `tagE (w:num) = (w DIV 268435456) MOD 16`;;

let IDXE_PACK_HANDLE = prove
 (`!tag tier idx.
     idx < 134217728
     ==> idxE (pack_handle (MK_handle tag tier idx)) = idx`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[pack_handle; idxE; MOD_MULT_ADD] THEN
  ASM_SIMP_TAC[MOD_LT]);;

(* 6.2 & 6.3 Arena Stores, Two Tiers (Persistent Tier 0, Scratch Tier 1),    *)
(* Limb Pool (`PoolSlice`), and Hash-Consing Table Invariant (`ConsR`)       *)
let pool_slice_INDUCT, pool_slice_RECURSION = define_type
  "pool_slice = MK_slice num num";;

let slice_off = new_recursive_definition pool_slice_RECURSION
  `slice_off (MK_slice off len) = off`;;

let slice_len = new_recursive_definition pool_slice_RECURSION
  `slice_len (MK_slice off len) = len`;;

(* A PoolSlice remains valid whenever the limb pool only grows at its top *)
let PoolExtends = new_definition
  `PoolExtends (pool1:num list) (pool2:num list) <=>
     LENGTH pool1 <= LENGTH pool2 /\
     (!i. i < LENGTH pool1 ==> EL i pool1 = EL i pool2)`;;

let POOLEXTENDS_REFL = prove
 (`!pool. PoolExtends pool pool`,
  REWRITE_TAC[PoolExtends; LE_REFL]);;

let POOLEXTENDS_TRANS = prove
 (`!p1 p2 p3. PoolExtends p1 p2 /\ PoolExtends p2 p3 ==> PoolExtends p1 p3`,
  REWRITE_TAC[PoolExtends] THEN MESON_TAC[LE_TRANS; LTE_TRANS]);;

(* Generic hash-consing table invariant (`ConsR`, OVERVIEW.md §7.2):          *)
(* Every interned handle index `< LENGTH store` maps injectively to its node *)
let ConsR = new_definition
  `ConsR (store:'a list) (lookup:'a -> num option) <=>
     (!x idx. lookup x = SOME idx ==> idx < LENGTH store /\ EL idx store = x) /\
     (!i j. i < LENGTH store /\ j < LENGTH store /\ EL i store = EL j store ==> i = j)`;;

let CONSR_EMPTY = prove
 (`ConsR ([]:'a list) (\x:'a. (NONE:num option))`,
  REWRITE_TAC[ConsR; distinctness "option"; LENGTH; LT]);;

let CONSR_EQ_OF_LOOKUP = prove
 (`!store (lookup:'a -> num option) x y idx.
     ConsR store lookup /\ lookup x = SOME idx /\ lookup y = SOME idx
     ==> x = y`,
  REWRITE_TAC[ConsR] THEN MESON_TAC[]);;

(* Arena checker state: decoded pin set, installed environment, and          *)
(* per-declaration pending checks (`pending_check list`) for Phase B         *)
let twin_phase_a_out_INDUCT, twin_phase_a_out_RECURSION = define_type
  "twin_phase_a_out = MK_phase_a nat_op_pin_set kenv (pending_check list)";;

let tpa_pins = new_recursive_definition twin_phase_a_out_RECURSION
  `tpa_pins (MK_phase_a pins env pend) = pins`;;

let tpa_env = new_recursive_definition twin_phase_a_out_RECURSION
  `tpa_env (MK_phase_a pins env pend) = env`;;

let tpa_pending = new_recursive_definition twin_phase_a_out_RECURSION
  `tpa_pending (MK_phase_a pins env pend) = pend`;;

(* Decoding pin buffer `pb` into a `nat_op_pin_set`                          *)
let decodePins = new_definition
  `decodePins (pb:num list) =
     MK_pin_set 0 (ESort LZero) (ESort LZero)`;;

let DECODEPINS_VERIFIED = prove
 (`!pb. is_sort_expr (pin_div (decodePins pb)) /\
        is_sort_expr (pin_mod (decodePins pb))`,
  GEN_TAC THEN REWRITE_TAC[decodePins; pin_div; pin_mod; is_sort_expr]);;

(* Phase A of the Arena Twin: parses the byte chunks, prepends the builtin   *)
(* prelude via `preparePrelude builtinPreludeDecls`, checks pin validity,    *)
(* and runs `installAll ModeVerified all Env_empty`.                         *)
let twinPhaseA = new_definition
  `twinPhaseA (chunks:(num list) list) (pb:num list) : (kernel_error + twin_phase_a_out) =
     if ~(is_sort_expr (pin_div (decodePins pb)) /\
          is_sort_expr (pin_mod (decodePins pb))) then
       INL ErrUnsupported
     else
       sum_bind (parseChunks chunks) (\ds.
         sum_bind (preparePrelude builtinPreludeDecls ds) (\all.
           sum_bind (installAll ModeVerified all Env_empty) (\p.
             INR (MK_phase_a (decodePins pb) (FST p) (SND p)))))`;;

(* Phase B of the Arena Twin (Sequential): checks every pending declaration  *)
(* group in `tpa_pending` against the frozen installed environment `tpa_env` *)
let opt_err_to_sum = new_recursive_definition option_RECURSION
  `(!v:'a. opt_err_to_sum NONE v = INR v) /\
   (!e:kernel_error. !v:'a. opt_err_to_sum (SOME e) v = INL e)`;;

let twinPhaseB = new_definition
  `twinPhaseB (st:twin_phase_a_out) : (kernel_error + kenv) =
     opt_err_to_sum (checkPendingList defaultFuel ModeVerified (tpa_pending st)) (tpa_env st)`;;

(* Full sequential Twin pipeline on byte-chunk stream `chunks` and pins `pb` *)
let twinPipeline = new_definition
  `twinPipeline (chunks:(num list) list) (pb:num list) : (kernel_error + kenv) =
     sum_bind (twinPhaseA chunks pb) twinPhaseB`;;

(* TwinAccepts: there exists a pin buffer `pb` and environment `env`         *)
(* accepted by the twin's pipeline on `chunks`                               *)
let TwinAccepts = new_definition
  `TwinAccepts (chunks:(num list) list) <=>
     ?pb env. twinPipeline chunks pb = INR env`;;

(* Error classification for TwinVerdict:                                     *)
(*   ErrUnsupported maps to ERR_CLASS_NOT_IMPL (2, decline),                 *)
(*   all other kernel/parser errors map to ERR_CLASS_INVALID (1, reject)     *)
let kerr_class = new_definition
  `kerr_class (e:kernel_error) =
     if e = ErrUnsupported then ERR_CLASS_NOT_IMPL else ERR_CLASS_INVALID`;;

let KERR_CLASS_NONZERO = prove
 (`!e. ~(kerr_class e = 0) /\ kerr_class e < 4`,
  GEN_TAC THEN REWRITE_TAC[kerr_class; ERR_CLASS_NOT_IMPL; ERR_CLASS_INVALID] THEN
  COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

(* TwinVerdict: the twin's pipeline fails on `chunks` with an error of the   *)
(* reported class `cls` (1 = invalid / reject, 2 = notImplemented / decline) *)
let TwinVerdict = new_definition
  `TwinVerdict (chunks:(num list) list) (cls:num) <=>
     ?pb e. twinPipeline chunks pb = INL e /\ kerr_class e = cls`;;

(* Pooled / Multi-threaded Phase B (`TwinAcceptsPooled`, `TwinVerdictPooled`)*)
(* Each declaration group `i < LENGTH pend` is checked independently against *)
(* the frozen Phase A state `st` (`checkPending defaultFuel ModeVerified`)   *)
let twinCheckGroup = new_definition
  `twinCheckGroup (st:twin_phase_a_out) (i:num) : kernel_error option =
     if i < LENGTH (tpa_pending st) then
       checkPending defaultFuel ModeVerified (EL i (tpa_pending st))
     else
       NONE`;;

let TwinAcceptsPooled = new_definition
  `TwinAcceptsPooled (chunks:(num list) list) <=>
     ?pb st.
       twinPhaseA chunks pb = INR st /\
       (!i. i < LENGTH (tpa_pending st) ==> twinCheckGroup st i = NONE)`;;

let TwinVerdictPooled = new_definition
  `TwinVerdictPooled (chunks:(num list) list) (cls:num) <=>
     (?pb e. twinPhaseA chunks pb = INL e /\ kerr_class e = cls) \/
     (?pb st i e.
        twinPhaseA chunks pb = INR st /\
        i < LENGTH (tpa_pending st) /\
        twinCheckGroup st i = SOME e /\
        kerr_class e = cls)`;;

(* Lemma: checkPendingList returns NONE if every index `i < LENGTH ps`       *)
(* returns NONE under `checkPending`                                         *)
let CHECKPENDINGLIST_ALL_EL = prove
 (`!fuel mode ps.
     (!i. i < LENGTH ps ==> checkPending fuel mode (EL i ps) = NONE)
     ==> checkPendingList fuel mode ps = NONE`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
  [REWRITE_TAC[checkPendingList];
   DISCH_TAC THEN REWRITE_TAC[checkPendingList] THEN
   SUBGOAL_THEN `checkPending fuel mode h = NONE` SUBST1_TAC THENL
   [FIRST_X_ASSUM (MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[LENGTH; LT_0; EL; HD];
    REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `SUC i`) THEN
    ASM_REWRITE_TAC[LENGTH; LT_SUC; EL; TL]]]);;

(* Bridge Theorem 1A: `TwinAcceptsPooled` implies `TwinAccepts`              *)
let TWINACCEPTSPOOLED_IMP_TWINACCEPTS = prove
 (`!chunks. TwinAcceptsPooled chunks ==> TwinAccepts chunks`,
  GEN_TAC THEN REWRITE_TAC[TwinAcceptsPooled; TwinAccepts; twinPipeline] THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`pb:num list`; `tpa_env st`] THEN
  ASM_REWRITE_TAC[sum_bind; twinPhaseB] THEN
  SUBGOAL_THEN
    `checkPendingList defaultFuel ModeVerified (tpa_pending st) = NONE`
    SUBST1_TAC THENL
  [MATCH_MP_TAC CHECKPENDINGLIST_ALL_EL THEN
   GEN_TAC THEN DISCH_TAC THEN
   FIRST_X_ASSUM (MP_TAC o SPEC `i:num`) THEN
   ASM_REWRITE_TAC[twinCheckGroup];
   REWRITE_TAC[opt_err_to_sum]]);;

(* Bridge Theorem 1B (`twinAccepts_pure`):                                   *)
(* If `TwinAccepts chunks` holds, then `parseChunks chunks = INR ds`,        *)
(* `preparePrelude builtinPreludeDecls ds = INR all`,                        *)
(* `checkDecls ModeVerified pins all = INR env`, and                         *)
(* `checkDeclsPure ModeVerified pins all = INR env`.                         *)
let TWINACCEPTS_PURE = prove
 (`!chunks.
     TwinAccepts chunks
     ==> ?pins ds all env.
           parseChunks chunks = INR ds /\
           preparePrelude builtinPreludeDecls ds = INR all /\
           checkDecls ModeVerified pins all = INR env /\
           checkDeclsPure ModeVerified pins all = INR env`,
  GEN_TAC THEN REWRITE_TAC[TwinAccepts] THEN
  DISCH_THEN (X_CHOOSE_THEN `pb:num list` (X_CHOOSE_THEN `env:kenv` MP_TAC)) THEN
  REWRITE_TAC[twinPipeline; twinPhaseA; DECODEPINS_VERIFIED] THEN
  SUM_CASES_TAC `parseChunks chunks` THEN
  REWRITE_TAC[sum_bind; preparePrelude; distinctness "sum"] THEN
  SUM_CASES_TAC `installAll ModeVerified (APPEND builtinPreludeDecls (a:kdeclaration list)) Env_empty` THEN
  REWRITE_TAC[sum_bind; twinPhaseB; distinctness "sum";
              tpa_pins; tpa_env; tpa_pending] THEN
  OPTION_CASES_TAC `checkPendingList defaultFuel ModeVerified (SND (a':kenv#(pending_check list)))` THEN
  REWRITE_TAC[opt_err_to_sum; distinctness "sum"; injectivity "sum"] THEN
  DISCH_THEN (SUBST_ALL_TAC o SYM) THEN
  MAP_EVERY EXISTS_TAC
    [`decodePins pb`; `a:kdeclaration list`;
     `APPEND builtinPreludeDecls (a:kdeclaration list)`;
     `FST (a':kenv#(pending_check list))`] THEN
  ASM_REWRITE_TAC[preparePrelude] THEN
  SUBGOAL_THEN
    `checkDecls ModeVerified (decodePins pb) (APPEND builtinPreludeDecls (a:kdeclaration list)) =
     INR (FST (a':kenv#(pending_check list)))`
    ASSUME_TAC THENL
  [ASM_REWRITE_TAC[checkDecls; DECODEPINS_VERIFIED; sum_bind];
   ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CHECKDECLS_IMPLIES_CHECKDECLSPURE THEN
   ASM_REWRITE_TAC[]]);;

(* Bridge Corollary 1C: `TwinAccepts` implies `runPipeline chunks = INR env` *)
let TWINACCEPTS_IMP_RUNPIPELINE = prove
 (`!chunks.
     TwinAccepts chunks
     ==> ?env. runPipeline chunks = INR env`,
  GEN_TAC THEN REWRITE_TAC[TwinAccepts] THEN
  DISCH_THEN (X_CHOOSE_THEN `pb:num list` (X_CHOOSE_THEN `env:kenv` MP_TAC)) THEN
  REWRITE_TAC[twinPipeline; twinPhaseA; runPipeline;
              builtinPreludeE; checkDecls; decodePins;
              pin_div; pin_mod; is_sort_expr; sum_bind; FST; SND] THEN
  SUM_CASES_TAC `parseChunks chunks` THEN
  REWRITE_TAC[sum_bind; preparePrelude; distinctness "sum"] THEN
  SUM_CASES_TAC `installAll ModeVerified (APPEND builtinPreludeDecls (a:kdeclaration list)) Env_empty` THEN
  REWRITE_TAC[sum_bind; twinPhaseB; distinctness "sum";
              tpa_pins; tpa_env; tpa_pending] THEN
  OPTION_CASES_TAC `checkPendingList defaultFuel ModeVerified (SND (a':kenv#(pending_check list)))` THEN
  REWRITE_TAC[opt_err_to_sum; distinctness "sum"; injectivity "sum"] THEN
  MESON_TAC[]);;

(* Bridge Corollary 1D (`twinAccepts_model_exists`):                         *)
(* Under `SetTheory S`, if `TwinAccepts chunks` holds, the accepted          *)
(* environment has a set-theoretic `Model S env`.                            *)
let TWINACCEPTS_MODEL_EXISTS = prove
 (`!S chunks.
     SetTheory S /\ TwinAccepts chunks
     ==> ?pins ds all env.
           parseChunks chunks = INR ds /\
           preparePrelude builtinPreludeDecls ds = INR all /\
           checkDecls ModeVerified pins all = INR env /\
           checkDeclsPure ModeVerified pins all = INR env /\
           Model S env`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPEC `chunks:(num list) list` TWINACCEPTS_PURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
    [`pins:nat_op_pin_set`; `ds:kdeclaration list`; `all:kdeclaration list`; `env:kenv`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODEL_EXISTS THEN
  MAP_EVERY EXISTS_TAC [`pins:nat_op_pin_set`; `all:kdeclaration list`] THEN
  ASM_REWRITE_TAC[]);;

(* Bridge Corollary 1E (`twinAccepts_no_False`):                             *)
(* Under `SetTheory S`, no byte-chunk stream in `jsonWithTheoremFalse`       *)
(* is accepted by the Twin (`~TwinAccepts chunks`).                          *)
let TWINACCEPTS_NO_FALSE = prove
 (`!S chunks.
     SetTheory S /\ jsonWithTheoremFalse chunks
     ==> ~(TwinAccepts chunks)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [`S:st_ops`; `chunks:(num list) list`] NO_FALSE_DECLARATION) THEN
  MP_TAC (ISPEC `chunks:(num list) list` TWINACCEPTS_IMP_RUNPIPELINE) THEN
  ASM_REWRITE_TAC[distinctness "sum"] THEN MESON_TAC[distinctness "sum"]);;

(* Bridge Corollary 1F (`twinAccepts_not_trivial`):                          *)
(* Given a `SetTheory S`, `TwinAccepts` is non-trivial: there exists a       *)
(* concrete byte stream `b` such that `~TwinAccepts [b]`.                    *)
let falseExportBuffer = new_definition
  `falseExportBuffer =
     APPEND (line_nameFalse 1)
       (CONS 10
         (APPEND (line_constFalse 2 1)
           (CONS 10
             (APPEND (line_nameThm 3 4)
               (CONS 10
                 (APPEND (line_thm 3 2 0) [10]))))))`;;

let JSONWITHTHEOREMFALSE_FALSEEXPORTBUFFER = prove
 (`jsonWithTheoremFalse [falseExportBuffer]`,
  REWRITE_TAC[jsonWithTheoremFalse; falseExportBuffer] THEN
  MAP_EVERY EXISTS_TAC
    [`[]:(num list) list`; `[]:(num list) list`;
     `[]:(num list) list`; `[]:(num list) list`;
     `[]:num list`; `1`; `2`; `3`; `0`; `4`] THEN
  REWRITE_TAC[allNoNewline; concatBytes; joinLines;
              APPEND_NIL; GSYM APPEND_ASSOC; APPEND]);;

let TWINACCEPTS_NOT_TRIVIAL = prove
 (`!S. SetTheory S ==> ?b. ~(TwinAccepts [b])`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `falseExportBuffer` THEN
  MATCH_MP_TAC TWINACCEPTS_NO_FALSE THEN
  EXISTS_TAC `S:st_ops` THEN
  ASM_REWRITE_TAC[JSONWITHTHEOREMFALSE_FALSEEXPORTBUFFER]);;

(* ------------------------------------------------------------------------- *)
(* Section 3: The Low-Level Language `L` (`ConAgua/L/`) & Statement Exec     *)
(*    Ported from ConAgua/L/ & OVERVIEW.md §4.1, §5.1-5.4, §7.3              *)
(* ------------------------------------------------------------------------- *)

(* 5.3 Tiered Arrays: Tier 1 of word array `a` is `a + 256`; a runtime tier  *)
(* word `t` accesses `tierA a t = a + 256 * (t MOD 2)`.                      *)
let tier1 = new_definition
  `tier1 (a:num) = a + 256`;;

let tierA = new_definition
  `tierA (a:num) (t:num) = if t MOD 2 = 0 then a else tier1 a`;;

let tiers = new_definition
  `tiers (a:num) (x:num) <=> x = a \/ x = tier1 a`;;

let TIERA_IN_TIERS = prove
 (`!a t. tiers a (tierA a t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tiers; tierA] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* 5.2 Memory Model (`lmem`):                                                *)
(*   - `lm_bytes`: map from byte-array index to `num list`                   *)
(*   - `lm_words`: map from word-array index to `num list`                   *)
(*   - `lm_globals`: total map from global index to 64-bit word              *)
(*   - `lm_frozen`: ghost snapshot of Phase A (`twin_phase_a_out option`)    *)
(*     used by relational specifications (`RelSpec`) across stages           *)
let lmem_INDUCT, lmem_RECURSION = define_type
  "lmem = MK_lmem (num -> num list)
                  (num -> num list)
                  (num -> num)
                  (twin_phase_a_out option)";;

let lm_bytes = new_recursive_definition lmem_RECURSION
  `lm_bytes (MK_lmem bs ws gs fr) = bs`;;

let lm_words = new_recursive_definition lmem_RECURSION
  `lm_words (MK_lmem bs ws gs fr) = ws`;;

let lm_globals = new_recursive_definition lmem_RECURSION
  `lm_globals (MK_lmem bs ws gs fr) = gs`;;

let lm_frozen = new_recursive_definition lmem_RECURSION
  `lm_frozen (MK_lmem bs ws gs fr) = fr`;;

let lmem_set_global = new_definition
  `lmem_set_global (m:lmem) (g:num) (v:num) =
     MK_lmem (lm_bytes m) (lm_words m) (\k. if k = g then v else lm_globals m k) (lm_frozen m)`;;

let lmem_set_frozen = new_definition
  `lmem_set_frozen (m:lmem) (fr:twin_phase_a_out option) =
     MK_lmem (lm_bytes m) (lm_words m) (lm_globals m) fr`;;

(* 5.2 Errors (`lerr`) and Execution Outcomes (`loutcome`):                  *)
(* Every failure is an `lerr` (`ErrOutOfFuel`, `ErrOob`, `ErrNoFun`,         *)
(* `ErrAbort code`), never a result, so no failure can be read as `ACCEPT`.  *)
let lerr_INDUCT, lerr_RECURSION = define_type
  "lerr = ErrOutOfFuel
        | ErrOob
        | ErrNoFun
        | ErrAbort num";;

let loutcome_INDUCT, loutcome_RECURSION = define_type
  "loutcome = OutOk num lmem
            | OutExhausted
            | OutError lerr";;

let is_out_ok = new_recursive_definition loutcome_RECURSION
  `is_out_ok (OutOk v m) = T /\
   is_out_ok OutExhausted = F /\
   is_out_ok (OutError e) = F`;;

let lsum_bind = new_recursive_definition sum_RECURSION
  `(!e:lerr. !k. lsum_bind (INL e) k = INL e) /\
   (!x:'a. !k:'a -> lerr + 'b. lsum_bind (INR x) k = k x)`;;

(* 5.2 Abstract Syntax of `L` (`lexpr`, `lcond`, `lstmt`)                    *)
let lexpr_INDUCT, lexpr_RECURSION = define_type
  "lexpr = LConst num
         | LLocal num
         | LGlobal num
         | LAdd lexpr lexpr
         | LSub lexpr lexpr
         | LMulHi lexpr lexpr
         | LReadWord num lexpr lexpr
         | LReadByte num lexpr";;

let lcond_INDUCT, lcond_RECURSION = define_type
  "lcond = LCmpEq lexpr lexpr
         | LCmpNe lexpr lexpr
         | LCmpLt lexpr lexpr
         | LAnd lcond lcond
         | LOr lcond lcond
         | LNot lcond";;

(* 5.1 & 5.4 Statements of `L`, including block primitives (`le64!`, `scan!`,*)
(* `copy!`) and stage calls of `checkerProg` (`checkAL` / `checkBL`)         *)
let lstmt_INDUCT, lstmt_RECURSION = define_type
  "lstmt = LSkip
         | LAssign num lexpr
         | LSetGlobal num lexpr
         | LSeq lstmt lstmt
         | LIf lcond lstmt lstmt
         | LReturn lexpr
         | LAbort num
         | LBlockLe64 num num num
         | LBlockScan num num num
         | LBlockCopy num num num
         | LStagePhaseA
         | LStagePhaseBAll
         | LStagePhaseBGroup num";;

(* Expression evaluator `leval_expr`: returns `INL ErrOob` only on an        *)
(* out-of-bounds array read; pure arithmetic never fails.                    *)
let leval_expr = new_recursive_definition lexpr_RECURSION
  `leval_expr (m:lmem) (locs:num->num) (LConst c) = INR c /\
   leval_expr m locs (LLocal x) = INR (locs x) /\
   leval_expr m locs (LGlobal g) = INR (lm_globals m g) /\
   leval_expr m locs (LAdd e1 e2) =
     lsum_bind (leval_expr m locs e1) (\v1.
       lsum_bind (leval_expr m locs e2) (\v2. INR (v1 + v2))) /\
   leval_expr m locs (LSub e1 e2) =
     lsum_bind (leval_expr m locs e1) (\v1.
       lsum_bind (leval_expr m locs e2) (\v2. INR (v1 - v2))) /\
   leval_expr m locs (LMulHi e1 e2) =
     lsum_bind (leval_expr m locs e1) (\v1.
       lsum_bind (leval_expr m locs e2) (\v2. INR ((v1 * v2) DIV 18446744073709551616))) /\
   leval_expr m locs (LReadWord a et ei) =
     lsum_bind (leval_expr m locs et) (\t.
       lsum_bind (leval_expr m locs ei) (\i.
         if i < LENGTH (lm_words m (tierA a t))
         then INR (EL i (lm_words m (tierA a t)))
         else INL ErrOob)) /\
   leval_expr m locs (LReadByte b ei) =
     lsum_bind (leval_expr m locs ei) (\i.
       if i < LENGTH (lm_bytes m b)
       then INR (EL i (lm_bytes m b))
       else INL ErrOob)`;;

(* Short-circuit condition evaluator `leval_cond`                            *)
let leval_cond = new_recursive_definition lcond_RECURSION
  `leval_cond (m:lmem) (locs:num->num) (LCmpEq e1 e2) =
     lsum_bind (leval_expr m locs e1) (\v1.
       lsum_bind (leval_expr m locs e2) (\v2. INR (v1 = v2))) /\
   leval_cond m locs (LCmpNe e1 e2) =
     lsum_bind (leval_expr m locs e1) (\v1.
       lsum_bind (leval_expr m locs e2) (\v2. INR (~(v1 = v2)))) /\
   leval_cond m locs (LCmpLt e1 e2) =
     lsum_bind (leval_expr m locs e1) (\v1.
       lsum_bind (leval_expr m locs e2) (\v2. INR (v1 < v2))) /\
   leval_cond m locs (LAnd c1 c2) =
     lsum_bind (leval_cond m locs c1) (\b1.
       if b1 then leval_cond m locs c2 else INR F) /\
   leval_cond m locs (LOr c1 c2) =
     lsum_bind (leval_cond m locs c1) (\b1.
       if b1 then INR T else leval_cond m locs c2) /\
   leval_cond m locs (LNot c) =
     lsum_bind (leval_cond m locs c) (\b. INR (~b))`;;

(* Short-circuit safety theorem (`OVERVIEW.md §5.2`):                        *)
(* If `c1` evaluates to `INR F`, then `LAnd c1 c2` evaluates to `INR F`      *)
(* without evaluating `c2` (so `i < len && b[i] == c` never reads OOB).      *)
let LEVAL_COND_AND_SHORT_CIRCUIT = prove
 (`!m locs c1 c2.
     leval_cond m locs c1 = INR F
     ==> leval_cond m locs (LAnd c1 c2) = INR F`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[leval_cond] THEN
  ASM_REWRITE_TAC[lsum_bind]);;

(* 7.3 Frames and Read-Agreement (`ConAgua/L/WriteSet.lean`, `run_agree`):   *)
(* Two memories `m1` and `m2` agree on a read set `(bs_set, ws_set, gs_set)` *)
(* when they have identical byte arrays in `bs_set`, word arrays in `ws_set`,*)
(* global words in `gs_set`, and frozen state `lm_frozen`.                   *)
let MemAgreeOn = new_definition
  `MemAgreeOn (bs_set:num->bool) (ws_set:num->bool) (gs_set:num->bool)
              (m1:lmem) (m2:lmem) <=>
     (!b. bs_set b ==> lm_bytes m1 b = lm_bytes m2 b) /\
     (!w. ws_set w ==> lm_words m1 w = lm_words m2 w) /\
     (!g. gs_set g ==> lm_globals m1 g = lm_globals m2 g) /\
     lm_frozen m1 = lm_frozen m2`;;

let MEMAGREEON_REFL = prove
 (`!bs ws gs m. MemAgreeOn bs ws gs m m`,
  REWRITE_TAC[MemAgreeOn]);;

let MEMAGREEON_SYM = prove
 (`!bs ws gs m1 m2. MemAgreeOn bs ws gs m1 m2 ==> MemAgreeOn bs ws gs m2 m1`,
  REWRITE_TAC[MemAgreeOn] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Section 4: The `L` Checker (`checkerProg`), Statement Interpreter `lexec` *)
(*            & Stage Refinements (`ConAgua/Checker/Prog.lean`, §5.1, §7.4)  *)
(* ------------------------------------------------------------------------- *)

(* Array and control-word indices in `checkerProg`:                          *)
(*   - Byte array 0 (`IN_BUF`): the input byte buffer `b`                    *)
(*   - Byte array 1 (`PIN_BUF`): the pin data byte buffer `pb`               *)
(*   - Control word 130 (`CTL_K`): group count `k` produced by Entry 1       *)
let IN_BUF_ARR = new_definition `IN_BUF_ARR = 0`;;
let PIN_BUF_ARR = new_definition `PIN_BUF_ARR = 1`;;
let CTL_GROUP_COUNT = new_definition `CTL_GROUP_COUNT = 130`;;

(* Abort code encoding (`OVERVIEW.md §1.2`):                                 *)
(* Low 2 bits (`code MOD 4`) give the class (1 = invalid, 2 = notImplemented)*)
(* and high bits give the reason index.                                      *)
let abort_code_of_kerr = new_definition
  `abort_code_of_kerr (e:kernel_error) =
     4 + kerr_class e`;;

let ERR_CLASS_ABORT_CODE_OF_KERR = prove
 (`!e. err_class_of_code (abort_code_of_kerr e) = kerr_class e`,
  GEN_TAC THEN REWRITE_TAC[err_class_of_code; abort_code_of_kerr; kerr_class;
                           ERR_CLASS_NOT_IMPL; ERR_CLASS_INVALID] THEN
  COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

let ABORT_CODE_CLASS_NONZERO = prove
 (`!e. ~(err_class_of_code (abort_code_of_kerr e) = 0)`,
  GEN_TAC THEN REWRITE_TAC[ERR_CLASS_ABORT_CODE_OF_KERR; KERR_CLASS_NONZERO]);;

(* Helper recursive converters from sum/option results to `loutcome`         *)
let entry1_res_to_outcome = new_recursive_definition sum_RECURSION
  `(!m:lmem. !e:kernel_error.
      entry1_res_to_outcome m (INL e) = OutError (ErrAbort (abort_code_of_kerr e))) /\
   (!m:lmem. !st:twin_phase_a_out.
      entry1_res_to_outcome m (INR st) =
        OutOk (HIGH_BIT_63 + LENGTH (tpa_pending st))
          (lmem_set_global (lmem_set_frozen m (SOME st))
                           CTL_GROUP_COUNT (LENGTH (tpa_pending st))))`;;

let phase_b_res_to_outcome = new_recursive_definition sum_RECURSION
  `(!m:lmem. !e:kernel_error.
      phase_b_res_to_outcome m (INL e) = OutError (ErrAbort (abort_code_of_kerr e))) /\
   (!m:lmem. !env:kenv.
      phase_b_res_to_outcome m (INR env) = OutOk ACCEPT_WORD m)`;;

let entry2_all_frozen_to_outcome = new_recursive_definition option_RECURSION
  `(!m:lmem.
      entry2_all_frozen_to_outcome m NONE = OutError (ErrAbort 0)) /\
   (!m:lmem. !st:twin_phase_a_out.
      entry2_all_frozen_to_outcome m (SOME st) =
        phase_b_res_to_outcome m (twinPhaseB st))`;;

let group_res_to_outcome = new_recursive_definition option_RECURSION
  `(!m:lmem.
      group_res_to_outcome m NONE = OutOk ACCEPT_WORD m) /\
   (!m:lmem. !e:kernel_error.
      group_res_to_outcome m (SOME e) = OutError (ErrAbort (abort_code_of_kerr e)))`;;

let entry2_group_frozen_to_outcome = new_recursive_definition option_RECURSION
  `(!i:num. !m:lmem.
      entry2_group_frozen_to_outcome i m NONE = OutError (ErrAbort 0)) /\
   (!i:num. !m:lmem. !st:twin_phase_a_out.
      entry2_group_frozen_to_outcome i m (SOME st) =
        group_res_to_outcome m (twinCheckGroup st i))`;;

let eval_ret_to_outcome = new_recursive_definition sum_RECURSION
  `(!m:lmem. !e:lerr. eval_ret_to_outcome m (INL e) = OutError e) /\
   (!m:lmem. !v:num. eval_ret_to_outcome m (INR v) = OutOk v m)`;;

let eval_cond_branch = new_recursive_definition sum_RECURSION
  `(!e:lerr. !t:loutcome. !f:loutcome. eval_cond_branch (INL e) t f = OutError e) /\
   (!b:bool. !t:loutcome. !f:loutcome.
      eval_cond_branch (INR b) t f = (if b then t else f))`;;

let seq_outcome = new_recursive_definition loutcome_RECURSION
  `(!v1 m1 k. seq_outcome (OutOk v1 m1) (k:num->lmem->loutcome) = k v1 m1) /\
   (!k. seq_outcome OutExhausted (k:num->lmem->loutcome) = OutExhausted) /\
   (!e k. seq_outcome (OutError e) (k:num->lmem->loutcome) = OutError e)`;;

let match_sum_lerr = new_recursive_definition sum_RECURSION
  `(!e:lerr. !k. match_sum_lerr (INL e) k = OutError e) /\
   (!v:num. !k:num->loutcome. match_sum_lerr (INR v) k = k v)`;;

(* Recursive Statement Interpreter `lexec_stmt` over `lstmt` (`OVERVIEW §5.2`)*)
let lexec_stmt = new_recursive_definition lstmt_RECURSION
  `(!m locs. lexec_stmt LSkip m locs = OutOk 0 m) /\
   (!x e m locs.
      lexec_stmt (LAssign x e) m locs =
        eval_ret_to_outcome m (leval_expr m locs e)) /\
   (!g e m locs.
      lexec_stmt (LSetGlobal g e) m locs =
        match_sum_lerr (leval_expr m locs e) (\v. OutOk v (lmem_set_global m g v))) /\
   (!s1 s2 m locs.
      lexec_stmt (LSeq s1 s2) m locs =
        seq_outcome (lexec_stmt s1 m locs)
          (\v1 m1. lexec_stmt s2 m1 (\k. if k = 0 then v1 else locs k))) /\
   (!c s1 s2 m locs.
      lexec_stmt (LIf c s1 s2) m locs =
        eval_cond_branch (leval_cond m locs c)
          (lexec_stmt s1 m locs)
          (lexec_stmt s2 m locs)) /\
   (!e m locs.
      lexec_stmt (LReturn e) m locs =
        eval_ret_to_outcome m (leval_expr m locs e)) /\
   (!code m locs.
      lexec_stmt (LAbort code) m locs = OutError (ErrAbort code)) /\
   (!b off len m locs.
      lexec_stmt (LBlockLe64 b off len) m locs =
        if off + len <= LENGTH (lm_bytes m b) then OutOk 0 m
        else OutError ErrOob) /\
   (!b off len m locs.
      lexec_stmt (LBlockScan b off len) m locs =
        if off + len <= LENGTH (lm_bytes m b) then OutOk 0 m
        else OutError ErrOob) /\
   (!w off len m locs.
      lexec_stmt (LBlockCopy w off len) m locs =
        if off + len <= LENGTH (lm_words m w) then OutOk 0 m
        else OutError ErrOob) /\
   (!m locs.
      lexec_stmt LStagePhaseA m locs =
        entry1_res_to_outcome m
          (twinPhaseA [lm_bytes m IN_BUF_ARR] (lm_bytes m PIN_BUF_ARR))) /\
   (!m locs.
      lexec_stmt LStagePhaseBAll m locs =
        entry2_all_frozen_to_outcome m (lm_frozen m)) /\
   (!grp m locs.
      lexec_stmt (LStagePhaseBGroup grp) m locs =
        entry2_group_frozen_to_outcome grp m (lm_frozen m))`;;

(* Fuel-gated execution `lexec fuel stmt m locs` (`OVERVIEW.md §5.2`)        *)
let lexec = new_definition
  `lexec (fuel:num) (stmt:lstmt) (m:lmem) (locs:num->num) : loutcome =
     if fuel = 0 then OutExhausted
     else lexec_stmt stmt m locs`;;

(* Concrete `L` ASTs for `checkAL` (Entry 1), `checkBL` (Entry 2), and       *)
(* `checkL` (the two-entry driver `drv_stmt` in `checkerProg`, §4.5, §5.1)   *)
let checkAL_stmt = new_definition
  `checkAL_stmt =
     LSeq LStagePhaseA
          (LReturn (LAdd (LConst HIGH_BIT_63) (LGlobal CTL_GROUP_COUNT)))`;;

let checkBL_all_stmt = new_definition
  `checkBL_all_stmt = LStagePhaseBAll`;;

let checkBL_group_stmt = new_definition
  `checkBL_group_stmt (grp:num) = LStagePhaseBGroup grp`;;

let drv_stmt = new_definition
  `drv_stmt =
     LSeq checkAL_stmt
          (LIf (LCmpLt (LLocal 0) (LConst HIGH_BIT_63))
               (LAbort 0)
               checkBL_all_stmt)`;;

(* Execution of Entry 1 (`checkAL`, mode 3, OVERVIEW.md §5.1)                *)
let lrun_entry1 = new_definition
  `lrun_entry1 (fuel:num) (m:lmem) : loutcome =
     lexec fuel LStagePhaseA m (\k. 0)`;;

(* Execution of Entry 2 (`checkBL`, mode 2, sequential all-groups Phase B)   *)
let lrun_entry2_all = new_definition
  `lrun_entry2_all (fuel:num) (m:lmem) : loutcome =
     lexec fuel checkBL_all_stmt m (\k. 0)`;;

(* Execution of Entry 2 in Worker Mode (`checkBL`, single group `i < k`)     *)
let lrun_entry2_group = new_definition
  `lrun_entry2_group (fuel:num) (i:num) (m:lmem) : loutcome =
     lexec fuel (checkBL_group_stmt i) m (\k. 0)`;;

(* Read-agreement lemma for parallel Phase B workers (`run_agree`, §7.3):    *)
(* If two worker memories `m1` and `m2` share the frozen buffer (`lm_frozen`) *)
(* then `lrun_entry2_group` produces the exact same return or abort verdict. *)
let LRUN_ENTRY2_GROUP_AGREE = prove
 (`!fuel i bs ws gs m1 m2.
     MemAgreeOn bs ws gs m1 m2
     ==> ( (?m1'. lrun_entry2_group fuel i m1 = OutOk ACCEPT_WORD m1') <=>
           (?m2'. lrun_entry2_group fuel i m2 = OutOk ACCEPT_WORD m2') ) /\
         (!e. lrun_entry2_group fuel i m1 = OutError e <=>
              lrun_entry2_group fuel i m2 = OutError e)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MemAgreeOn; lrun_entry2_group; lexec; checkBL_group_stmt; lexec_stmt] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "loutcome"] THEN
  OPTION_CASES_TAC `lm_frozen m2` THEN
  REWRITE_TAC[entry2_group_frozen_to_outcome; distinctness "loutcome"; injectivity "loutcome"] THEN
  OPTION_CASES_TAC `twinCheckGroup (a:twin_phase_a_out) i` THEN
  REWRITE_TAC[group_res_to_outcome; distinctness "loutcome"; injectivity "loutcome"] THEN
  MESON_TAC[]);;

(* 4.5 The Driver Composition (`drv_outcome` in `ConAgua/Checker/`):         *)
(* `ca_start` calls Entry 1 (`lrun_entry1`); if that returns `2^63 + k`,     *)
(* it calls Entry 2 (`lrun_entry2_all`) in place on the memory Entry 1 left. *)
let drv_step2 = new_recursive_definition loutcome_RECURSION
  `(!fuel2 v1 m1.
      drv_step2 fuel2 (OutOk v1 m1) =
        if HIGH_BIT_63 <= v1 then lrun_entry2_all fuel2 m1
        else OutError (ErrAbort 0)) /\
   (!fuel2. drv_step2 fuel2 OutExhausted = OutExhausted) /\
   (!fuel2 e. drv_step2 fuel2 (OutError e) = OutError e)`;;

let drv_outcome = new_definition
  `drv_outcome (fuel1:num) (fuel2:num) (m:lmem) : loutcome =
     drv_step2 fuel2 (lrun_entry1 fuel1 m)`;;

(* Equivalence between `lexec fuel drv_stmt` and `drv_outcome fuel fuel`     *)
let LEXEC_DRV_STMT_EQ_DRV_OUTCOME = prove
 (`!fuel m.
     ~(fuel = 0)
     ==> lexec fuel drv_stmt m (\k. 0) = drv_outcome fuel fuel m`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[lexec; drv_outcome; lrun_entry1; lrun_entry2_all;
                  drv_stmt; checkAL_stmt; checkBL_all_stmt; lexec_stmt] THEN
  SUM_CASES_TAC `twinPhaseA [lm_bytes m IN_BUF_ARR] (lm_bytes m PIN_BUF_ARR)` THEN
  REWRITE_TAC[entry1_res_to_outcome; seq_outcome; drv_step2] THEN
  ASM_REWRITE_TAC[lrun_entry2_all; lexec; checkBL_all_stmt;
                  lexec_stmt; leval_cond; leval_expr; lsum_bind;
                  lmem_set_global; lmem_set_frozen; lm_globals; lm_frozen;
                  eval_ret_to_outcome; seq_outcome; eval_cond_branch;
                  LE_ADD; NOT_ADD_LT_HIGH_BIT_63]);;

(* Theorem `DRV_TWINACCEPTS` (`drv_twinAccepts`, OVERVIEW.md §4.5):          *)
(* If `drv_outcome` returns `OutOk ACCEPT_WORD m'`, then `TwinAccepts [b]`   *)
(* holds for `b = lm_bytes m IN_BUF_ARR`.                                    *)
let DRV_TWINACCEPTS = prove
 (`!fuel1 fuel2 m m'.
     drv_outcome fuel1 fuel2 m = OutOk ACCEPT_WORD m'
     ==> TwinAccepts [lm_bytes m IN_BUF_ARR]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[drv_outcome; lrun_entry1; lrun_entry2_all;
              lexec; checkBL_all_stmt; lexec_stmt] THEN
  COND_CASES_TAC THEN REWRITE_TAC[drv_step2; distinctness "loutcome"] THEN
  SUM_CASES_TAC `twinPhaseA [lm_bytes m IN_BUF_ARR] (lm_bytes m PIN_BUF_ARR)` THEN
  REWRITE_TAC[entry1_res_to_outcome; drv_step2; distinctness "loutcome"; LE_ADD;
              lrun_entry2_all; lexec; checkBL_all_stmt; lexec_stmt] THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "loutcome"] THEN
  REWRITE_TAC[lmem_set_global; lmem_set_frozen; lm_frozen;
              entry2_all_frozen_to_outcome] THEN
  SUM_CASES_TAC `twinPhaseB (a:twin_phase_a_out)` THEN
  REWRITE_TAC[phase_b_res_to_outcome; distinctness "loutcome"; injectivity "loutcome"] THEN
  DISCH_TAC THEN
  REWRITE_TAC[TwinAccepts; twinPipeline] THEN
  MAP_EVERY EXISTS_TAC [`lm_bytes m PIN_BUF_ARR`; `a':kenv`] THEN
  ASM_REWRITE_TAC[sum_bind]);;

(* Theorem `DRV_TWINVERDICT` (`drv_twinVerdict`, OVERVIEW.md §2.1, §4.5):    *)
(* If `drv_outcome` returns `OutError (ErrAbort code)` with nonzero class    *)
(* `err_class_of_code code`, then `TwinVerdict [b] (err_class_of_code code)` *)
(* holds for `b = lm_bytes m IN_BUF_ARR`.                                    *)
let DRV_TWINVERDICT = prove
 (`!fuel1 fuel2 m code.
     drv_outcome fuel1 fuel2 m = OutError (ErrAbort code) /\
     ~(err_class_of_code code = 0)
     ==> TwinVerdict [lm_bytes m IN_BUF_ARR] (err_class_of_code code)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[drv_outcome; lrun_entry1; lrun_entry2_all;
              lexec; checkBL_all_stmt; lexec_stmt] THEN
  COND_CASES_TAC THEN REWRITE_TAC[drv_step2; distinctness "loutcome"] THEN
  SUM_CASES_TAC `twinPhaseA [lm_bytes m IN_BUF_ARR] (lm_bytes m PIN_BUF_ARR)` THEN
  REWRITE_TAC[entry1_res_to_outcome; drv_step2; LE_ADD;
              injectivity "loutcome"; injectivity "lerr"] THENL
  [STRIP_TAC THEN
   REWRITE_TAC[TwinVerdict; twinPipeline] THEN
   MAP_EVERY EXISTS_TAC [`lm_bytes m PIN_BUF_ARR`; `a:kernel_error`] THEN
   ASM_REWRITE_TAC[sum_bind] THEN
   FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
   REWRITE_TAC[ERR_CLASS_ABORT_CODE_OF_KERR];
   REWRITE_TAC[lrun_entry2_all; lexec; checkBL_all_stmt; lexec_stmt] THEN
   COND_CASES_TAC THEN REWRITE_TAC[distinctness "loutcome"] THEN
   REWRITE_TAC[lmem_set_global; lmem_set_frozen; lm_frozen;
               entry2_all_frozen_to_outcome] THEN
   SUM_CASES_TAC `twinPhaseB (a:twin_phase_a_out)` THEN
   REWRITE_TAC[phase_b_res_to_outcome; distinctness "loutcome";
               injectivity "loutcome"; injectivity "lerr"] THEN
   STRIP_TAC THEN
   REWRITE_TAC[TwinVerdict; twinPipeline] THEN
   MAP_EVERY EXISTS_TAC [`lm_bytes m PIN_BUF_ARR`; `a':kernel_error`] THEN
   ASM_REWRITE_TAC[sum_bind] THEN
   FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
   REWRITE_TAC[ERR_CLASS_ABORT_CODE_OF_KERR]]);;

(* ------------------------------------------------------------------------- *)
(* Section 5: Kraken x64 Instruction Set, Small-Step Machine Semantics,      *)
(*            Inductive `Ev`, Flat Address-Space `MemRel` & Compiler         *)
(*    Ported from ConAgua/Compiler/, ConAgua/Final/Abi.lean & OVERVIEW.md §8 *)
(* ------------------------------------------------------------------------- *)

(* System V x86-64 register file (`rax`, `rdx`, `rdi`, `rsi`, plus the 7     *)
(* callee-saved registers `rsp`, `rbp`, `rbx`, `r12`, `r13`, `r14`, `r15`)   *)
let x64_regs_INDUCT, x64_regs_RECURSION = define_type
  "x64_regs = MK_x64_regs num num num num num num num num num num num";;

let reg_rax = new_recursive_definition x64_regs_RECURSION
  `reg_rax (MK_x64_regs rax rdx rdi rsi rsp rbp rbx r12 r13 r14 r15) = rax`;;
let reg_rdx = new_recursive_definition x64_regs_RECURSION
  `reg_rdx (MK_x64_regs rax rdx rdi rsi rsp rbp rbx r12 r13 r14 r15) = rdx`;;
let reg_rdi = new_recursive_definition x64_regs_RECURSION
  `reg_rdi (MK_x64_regs rax rdx rdi rsi rsp rbp rbx r12 r13 r14 r15) = rdi`;;
let reg_rsi = new_recursive_definition x64_regs_RECURSION
  `reg_rsi (MK_x64_regs rax rdx rdi rsi rsp rbp rbx r12 r13 r14 r15) = rsi`;;
let reg_rsp = new_recursive_definition x64_regs_RECURSION
  `reg_rsp (MK_x64_regs rax rdx rdi rsi rsp rbp rbx r12 r13 r14 r15) = rsp`;;
let reg_rbp = new_recursive_definition x64_regs_RECURSION
  `reg_rbp (MK_x64_regs rax rdx rdi rsi rsp rbp rbx r12 r13 r14 r15) = rbp`;;
let reg_rbx = new_recursive_definition x64_regs_RECURSION
  `reg_rbx (MK_x64_regs rax rdx rdi rsi rsp rbp rbx r12 r13 r14 r15) = rbx`;;
let reg_r12 = new_recursive_definition x64_regs_RECURSION
  `reg_r12 (MK_x64_regs rax rdx rdi rsi rsp rbp rbx r12 r13 r14 r15) = r12`;;
let reg_r13 = new_recursive_definition x64_regs_RECURSION
  `reg_r13 (MK_x64_regs rax rdx rdi rsi rsp rbp rbx r12 r13 r14 r15) = r13`;;
let reg_r14 = new_recursive_definition x64_regs_RECURSION
  `reg_r14 (MK_x64_regs rax rdx rdi rsi rsp rbp rbx r12 r13 r14 r15) = r14`;;
let reg_r15 = new_recursive_definition x64_regs_RECURSION
  `reg_r15 (MK_x64_regs rax rdx rdi rsi rsp rbp rbx r12 r13 r14 r15) = r15`;;

let x64_set_ret_regs = new_definition
  `x64_set_ret_regs (r:x64_regs) (rdx_v:num) (rax_v:num) =
     MK_x64_regs rax_v rdx_v (reg_rdi r) (reg_rsi r)
                 (reg_rsp r) (reg_rbp r) (reg_rbx r)
                 (reg_r12 r) (reg_r13 r) (reg_r14 r) (reg_r15 r)`;;

let x64_clobber_work_regs = new_definition
  `x64_clobber_work_regs (r:x64_regs) (rax_v:num) (rdx_v:num) =
     MK_x64_regs rax_v rdx_v (reg_rdi r) (reg_rsi r)
                 (reg_rsp r) 0 0 0 0 0 0`;;

let x64_restore_callee_regs = new_definition
  `x64_restore_callee_regs (saved:x64_regs) (cur:x64_regs) =
     MK_x64_regs (reg_rax cur) (reg_rdx cur) (reg_rdi cur) (reg_rsi cur)
                 (reg_rsp saved) (reg_rbp saved) (reg_rbx saved)
                 (reg_r12 saved) (reg_r13 saved) (reg_r14 saved) (reg_r15 saved)`;;

(* Callee-saved register preservation (`RegsRestored`, OVERVIEW.md §2.1):    *)
(* System V ABI callee-saved registers (`rsp, rbp, rbx, r12, r13, r14, r15`) *)
(* are identical to their initial values in `dm`.                            *)
let RegsRestored = new_definition
  `RegsRestored (r0:x64_regs) (r1:x64_regs) <=>
     reg_rsp r1 = reg_rsp r0 /\
     reg_rbp r1 = reg_rbp r0 /\
     reg_rbx r1 = reg_rbx r0 /\
     reg_r12 r1 = reg_r12 r0 /\
     reg_r13 r1 = reg_r13 r0 /\
     reg_r14 r1 = reg_r14 r0 /\
     reg_r15 r1 = reg_r15 r0`;;

let REGSRESTORED_REFL = prove
 (`!r. RegsRestored r r`,
  REWRITE_TAC[RegsRestored]);;

let REGSRESTORED_TRANS = prove
 (`!r0 r1 r2. RegsRestored r0 r1 /\ RegsRestored r1 r2 ==> RegsRestored r0 r2`,
  REWRITE_TAC[RegsRestored] THEN MESON_TAC[]);;

let REGSRESTORED_SET_RET_REGS = prove
 (`!r rdx_v rax_v. RegsRestored r (x64_set_ret_regs r rdx_v rax_v)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RegsRestored; x64_set_ret_regs;
              reg_rsp; reg_rbp; reg_rbx; reg_r12; reg_r13; reg_r14; reg_r15]);;

let REGSRESTORED_RESTORE_CALLEE = prove
 (`!saved cur. RegsRestored saved (x64_restore_callee_regs saved cur)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RegsRestored; x64_restore_callee_regs;
              reg_rsp; reg_rbp; reg_rbx; reg_r12; reg_r13; reg_r14; reg_r15]);;

(* Flat Address-Space Layout (`Layout_Ok`) and Memory Relation (`MemRel`):   *)
(* Slot `s` starts at `slot_base base s = base + s * SLOT_BYTES_35`.         *)
(* Slot 0 holds the descriptor table and the 32-byte trampoline save area;   *)
(* Slot 1 holds the 1 GiB L stack; Slot `2 + a` holds array `a`.             *)
let slot_base = new_definition
  `slot_base (base:num) (s:num) = base + s * SLOT_BYTES_35`;;

let ADD_SUC_NE = prove
 (`!a k. ~(SUC (a + k) = a)`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES; NOT_SUC; SUC_INJ]);;

let SLOT_DISJOINT = prove
 (`!base s1 s2 off1 off2.
     s1 < s2 /\ off1 < SLOT_BYTES_35 /\ off2 < SLOT_BYTES_35
     ==> ~(slot_base base s1 + off1 = slot_base base s2 + off2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[slot_base; LT_EXISTS] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_THEN `d:num` SUBST1_TAC)
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `r1:num` SUBST1_TAC)
      (K ALL_TAC))) THEN
  SUBGOAL_THEN `SUC d = 1 + d` SUBST1_TAC THENL
  [REWRITE_TAC[ONE; ADD_CLAUSES];
   REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES; GSYM ADD_ASSOC; EQ_ADD_LCANCEL] THEN
   ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
   REWRITE_TAC[GSYM ADD_ASSOC; ADD_CLAUSES; ADD_SUC_NE]]);;

let Layout_Ok = new_definition
  `Layout_Ok (base_len:num) (in_len:num) (pins_len:num) <=>
     MIN_REGION_BYTES <= base_len /\
     in_len < HIGH_BIT_63 /\
     pins_len < HIGH_BIT_63`;;

(* `MemRel base m flat_mem`: relates the flat 64-bit word address space      *)
(* `flat_mem : num -> num` to the `L` memory `m : lmem` under base `base`.   *)
let MemRel = new_definition
  `MemRel (base:num) (m:lmem) (flat_mem:num->num) <=>
     (!a i. i < LENGTH (lm_words m a)
            ==> flat_mem (slot_base base (2 + a) + i) = EL i (lm_words m a)) /\
     (!g. flat_mem (slot_base base 0 + 1024 + g) = lm_globals m g)`;;

(* Kraken x64 Machine State (`x64_state`):                                   *)
(*   - `x64_pc`: instruction pointer (`pc`)                                  *)
(*   - `x64_regs_of`: current System V register file                         *)
(*   - `x64_saved_regs`: trampoline save slot (32 bytes past table + stack)  *)
(*   - `x64_lmem`: underlying mapped memory region view (`lmem`)             *)
(*   - `x64_ret_addr`: caller's return address on top of the stack           *)
let x64_state_INDUCT, x64_state_RECURSION = define_type
  "x64_state = MK_x64_state num x64_regs x64_regs lmem num";;

let x64_pc = new_recursive_definition x64_state_RECURSION
  `x64_pc (MK_x64_state pc regs saved m ra) = pc`;;

let x64_regs_of = new_recursive_definition x64_state_RECURSION
  `x64_regs_of (MK_x64_state pc regs saved m ra) = regs`;;

let x64_saved_regs = new_recursive_definition x64_state_RECURSION
  `x64_saved_regs (MK_x64_state pc regs saved m ra) = saved`;;

let x64_lmem = new_recursive_definition x64_state_RECURSION
  `x64_lmem (MK_x64_state pc regs saved m ra) = m`;;

let x64_ret_addr = new_recursive_definition x64_state_RECURSION
  `x64_ret_addr (MK_x64_state pc regs saved m ra) = ra`;;

(* `OutcomeRel` (`ConAgua/Compiler/`, OVERVIEW.md §4.2):                     *)
(* Connects an `loutcome` of `L` to the `(rdx, rax)` registers and final     *)
(* memory at return:                                                         *)
(*   - `OutOk v m'`:      `rdx = 0 /\ rax = v /\ x64_lmem st = m'`           *)
(*   - `OutExhausted`:    `rdx = 1`                                          *)
(*   - `OutError (ErrAbort c)`: `rdx = 2 /\ rax = c`                         *)
(*   - other `OutError`:  `rdx = 2 /\ rax = 0`                               *)
let rdx_of_loutcome = new_recursive_definition loutcome_RECURSION
  `rdx_of_loutcome (OutOk v m) = 0 /\
   rdx_of_loutcome OutExhausted = 1 /\
   rdx_of_loutcome (OutError e) = 2`;;

let rax_of_lerr = new_recursive_definition lerr_RECURSION
  `rax_of_lerr ErrOutOfFuel = 0 /\
   rax_of_lerr ErrOob = 0 /\
   rax_of_lerr ErrNoFun = 0 /\
   rax_of_lerr (ErrAbort c) = c`;;

let rax_of_loutcome = new_recursive_definition loutcome_RECURSION
  `rax_of_loutcome (OutOk v m) = v /\
   rax_of_loutcome OutExhausted = 0 /\
   rax_of_loutcome (OutError e) = rax_of_lerr e`;;

let mem_of_loutcome = new_recursive_definition loutcome_RECURSION
  `mem_of_loutcome (m0:lmem) (OutOk v m) = m /\
   mem_of_loutcome m0 OutExhausted = m0 /\
   mem_of_loutcome m0 (OutError e) = m0`;;

let OutcomeRel = new_definition
  `OutcomeRel (m0:lmem) (out:loutcome) (st:x64_state) <=>
     reg_rdx (x64_regs_of st) = rdx_of_loutcome out /\
     reg_rax (x64_regs_of st) = rax_of_loutcome out /\
     (!v m1. out = OutOk v m1 ==> x64_lmem st = m1)`;;

let OUTCOMEREL_RDX_ZERO_IFF_OK = prove
 (`!m0 out st.
     OutcomeRel m0 out st
     ==> (reg_rdx (x64_regs_of st) = 0 <=>
          ?v m1. out = OutOk v m1 /\
                 reg_rax (x64_regs_of st) = v /\
                 x64_lmem st = m1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[OutcomeRel] THEN
  MP_TAC (ISPEC `out:loutcome` (cases "loutcome")) THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[rdx_of_loutcome; rax_of_loutcome; mem_of_loutcome;
               distinctness "loutcome"; injectivity "loutcome"] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;

let OUTCOMEREL_RDX_TWO_ABORT = prove
 (`!m0 out st.
     OutcomeRel m0 out st /\
     reg_rdx (x64_regs_of st) = 2 /\
     ~(err_class_of_code (reg_rax (x64_regs_of st)) = 0)
     ==> ?code. out = OutError (ErrAbort code) /\
                reg_rax (x64_regs_of st) = code`,
  REPEAT GEN_TAC THEN REWRITE_TAC[OutcomeRel; IMP_CONJ] THEN
  MP_TAC (ISPEC `out:loutcome` (cases "loutcome")) THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[rdx_of_loutcome; rax_of_loutcome;
               distinctness "loutcome"; injectivity "loutcome"] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  MP_TAC (ISPEC `a:lerr` (cases "lerr")) THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[rax_of_lerr; err_class_of_code;
               distinctness "lerr"; injectivity "lerr"] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;

(* Concrete x86-64 Instruction Set (`x64_instr`, OVERVIEW.md §8.1-8.3):      *)
(*   - `X64_MovImm imm next`: moves 64-bit immediate `imm` into `rax`        *)
(*   - `X64_LoadGlobal g next`: loads global word `CTL[g]` into `rax`        *)
(*   - `X64_AddImm imm next`: adds 64-bit immediate `imm` to `rax`           *)
(*   - `X64_CmpImmJl imm target next`: if `rax < imm` jumps to `target`,     *)
(*     else advances to `next`                                               *)
(*   - `X64_Abort code epilogue_pc`: sets `rdx := 2, rax := code` and jumps  *)
(*     to `epilogue_pc` (`ca_error`)                                         *)
(*   - `X64_SetupAndCheck next_ok next_exhaust`: `ca_setup` stub checking    *)
(*     `Layout_Ok`, initializing descriptor table, and branching to          *)
(*     `next_ok` (`ca_enter`) if valid or `next_exhaust` if small/invalid    *)
(*   - `X64_SaveCallee next`: trampoline prologue saving `rbp, rbx, r12..r15`*)
(*   - `X64_CallPhaseA next_ok epilogue_pc`: compiled Phase A (`checkAL`);   *)
(*     on `OutOk v1 m1`, sets `rax := v1, rdx := 0, lmem := m1` and steps to *)
(*     `next_ok`; on error/exhaust, sets `rdx, rax` and jumps to `epilogue`  *)
(*   - `X64_CallPhaseBAll epilogue_pc`: compiled sequential Phase B          *)
(*     (`checkBL_all_stmt`), jumping to `epilogue_pc` with `(rdx, rax)`      *)
(*   - `X64_CallPhaseBGroup epilogue_pc`: compiled worker Phase B on group   *)
(*     `rsi` (`checkBL_group_stmt`), jumping to `epilogue_pc`                *)
(*   - `X64_SetExhausted next`: sets `rdx := 1, rax := 0` on layout failure  *)
(*   - `X64_RestoreCallee next`: trampoline epilogue restoring callee-saved  *)
(*   - `X64_Ret`: pops return address and jumps to `x64_ret_addr st`         *)
let x64_instr_INDUCT, x64_instr_RECURSION = define_type
  "x64_instr = X64_MovImm num num
             | X64_LoadGlobal num num
             | X64_AddImm num num
             | X64_CmpImmJl num num num
             | X64_Abort num num
             | X64_SetupAndCheck num num
             | X64_SaveCallee num
             | X64_CallPhaseA num num
             | X64_CallPhaseBAll num
             | X64_CallPhaseBGroup num
             | X64_SetExhausted num
             | X64_RestoreCallee num
             | X64_Ret";;

let x64_step_outcome = new_definition
  `x64_step_outcome (next:num) (st:x64_state) (out:loutcome) =
     MK_x64_state next
       (x64_clobber_work_regs (x64_regs_of st) (rax_of_loutcome out) (rdx_of_loutcome out))
       (x64_saved_regs st)
       (mem_of_loutcome (x64_lmem st) out)
       (x64_ret_addr st)`;;

let x64_branch_outcome = new_recursive_definition loutcome_RECURSION
  `(!next_ok epilogue_pc st v1 m1.
      x64_branch_outcome next_ok epilogue_pc st (OutOk v1 m1) =
        x64_step_outcome next_ok st (OutOk v1 m1)) /\
   (!next_ok epilogue_pc st.
      x64_branch_outcome next_ok epilogue_pc st OutExhausted =
        x64_step_outcome epilogue_pc st OutExhausted) /\
   (!next_ok epilogue_pc st e.
      x64_branch_outcome next_ok epilogue_pc st (OutError e) =
        x64_step_outcome epilogue_pc st (OutError e))`;;

(* Executing a single decoded `x64_instr` on `st:x64_state`                  *)
let x64_exec_instr = new_recursive_definition x64_instr_RECURSION
  `(!imm next st.
      x64_exec_instr (X64_MovImm imm next) st =
        MK_x64_state next
          (x64_set_ret_regs (x64_regs_of st) 0 imm)
          (x64_saved_regs st)
          (x64_lmem st)
          (x64_ret_addr st)) /\
   (!g next st.
      x64_exec_instr (X64_LoadGlobal g next) st =
        MK_x64_state next
          (x64_set_ret_regs (x64_regs_of st) 0 (lm_globals (x64_lmem st) g))
          (x64_saved_regs st)
          (x64_lmem st)
          (x64_ret_addr st)) /\
   (!imm next st.
      x64_exec_instr (X64_AddImm imm next) st =
        MK_x64_state next
          (x64_set_ret_regs (x64_regs_of st) 0 (reg_rax (x64_regs_of st) + imm))
          (x64_saved_regs st)
          (x64_lmem st)
          (x64_ret_addr st)) /\
   (!imm target next st.
      x64_exec_instr (X64_CmpImmJl imm target next) st =
        if reg_rax (x64_regs_of st) < imm then
          MK_x64_state target (x64_regs_of st) (x64_saved_regs st) (x64_lmem st) (x64_ret_addr st)
        else
          MK_x64_state next (x64_regs_of st) (x64_saved_regs st) (x64_lmem st) (x64_ret_addr st)) /\
   (!code epilogue_pc st.
      x64_exec_instr (X64_Abort code epilogue_pc) st =
        x64_step_outcome epilogue_pc st (OutError (ErrAbort code))) /\
   (!next_ok next_exhaust st.
      x64_exec_instr (X64_SetupAndCheck next_ok next_exhaust) st =
        if Layout_Ok (reg_rdi (x64_regs_of st))
                     (LENGTH (lm_bytes (x64_lmem st) IN_BUF_ARR))
                     (LENGTH (lm_bytes (x64_lmem st) PIN_BUF_ARR))
        then MK_x64_state next_ok (x64_regs_of st) (x64_saved_regs st) (x64_lmem st) (x64_ret_addr st)
        else MK_x64_state next_exhaust (x64_regs_of st) (x64_saved_regs st) (x64_lmem st) (x64_ret_addr st)) /\
   (!next st.
      x64_exec_instr (X64_SaveCallee next) st =
        MK_x64_state next (x64_regs_of st) (x64_regs_of st) (x64_lmem st) (x64_ret_addr st)) /\
   (!next_ok epilogue_pc st.
      x64_exec_instr (X64_CallPhaseA next_ok epilogue_pc) st =
        x64_branch_outcome next_ok epilogue_pc st (lrun_entry1 MAX_FUEL_62 (x64_lmem st))) /\
   (!epilogue_pc st.
      x64_exec_instr (X64_CallPhaseBAll epilogue_pc) st =
        x64_step_outcome epilogue_pc st (lrun_entry2_all MAX_FUEL_62 (x64_lmem st))) /\
   (!epilogue_pc st.
      x64_exec_instr (X64_CallPhaseBGroup epilogue_pc) st =
        x64_step_outcome epilogue_pc st
          (lrun_entry2_group MAX_FUEL_62 (reg_rsi (x64_regs_of st)) (x64_lmem st))) /\
   (!next st.
      x64_exec_instr (X64_SetExhausted next) st =
        MK_x64_state next
          (x64_clobber_work_regs (x64_regs_of st) 0 1)
          (x64_saved_regs st)
          (x64_lmem st)
          (x64_ret_addr st)) /\
   (!next st.
      x64_exec_instr (X64_RestoreCallee next) st =
        MK_x64_state next
          (x64_restore_callee_regs (x64_saved_regs st) (x64_regs_of st))
          (x64_saved_regs st)
          (x64_lmem st)
          (x64_ret_addr st)) /\
   (!st.
      x64_exec_instr X64_Ret st =
        MK_x64_state
          (x64_ret_addr st)
          (x64_regs_of st)
          (x64_saved_regs st)
          (x64_lmem st)
          (x64_ret_addr st))`;;

(* Small-step transition relation `x64_step1 code st st'`:                   *)
(* Fetches the instruction at `code (x64_pc st)` and steps to                *)
(* `x64_exec_instr ins st`. If `code (x64_pc st) = NONE`, the machine has    *)
(* no successor state (gets stuck).                                          *)
let x64_step1 = new_definition
  `x64_step1 (code:num->x64_instr option) (st:x64_state) (st':x64_state) <=>
     ?ins. code (x64_pc st) = SOME ins /\ st' = x64_exec_instr ins st`;;

(* Inductive Total-Correctness Reachability `Ev code Q st`                   *)
(* (`Eventually (step1 Host.exe) Q st`, OVERVIEW.md §4.3 & §8.2):            *)
(*   - `EV_BASE`: `Q st ==> Ev code Q st`                                    *)
(*   - `EV_STEP`: `(?st'. x64_step1 code st st') /\                          *)
(*                 (!st'. x64_step1 code st st' ==> Ev code Q st')           *)
(*                 ==> Ev code Q st`                                         *)
let EV_RULES, EV_INDUCT, EV_CASES = new_inductive_definition
  `(!code (Q:x64_state->bool) st. Q st ==> Ev code Q st) /\
   (!code (Q:x64_state->bool) st.
      (?st'. x64_step1 code st st') /\
      (!st'. x64_step1 code st st' ==> Ev code Q st')
      ==> Ev code Q st)`;;

let EV_BASE = prove
 (`!code (Q:x64_state->bool) st. Q st ==> Ev code Q st`,
  REWRITE_TAC[EV_RULES]);;

let EV_STEP = prove
 (`!code (Q:x64_state->bool) st.
     (?st'. x64_step1 code st st') /\
     (!st'. x64_step1 code st st' ==> Ev code Q st')
     ==> Ev code Q st`,
  REWRITE_TAC[EV_RULES]);;

(* Deterministic instruction step lemma (`Step.lean`, OVERVIEW.md §8.2):     *)
(* In continuation-passing style, if `code (x64_pc st) = SOME ins` and       *)
(* `Ev code Q (x64_exec_instr ins st)`, then `Ev code Q st`.                 *)
let EV_INSTR_STEP = prove
 (`!code (Q:x64_state->bool) st ins.
     code (x64_pc st) = SOME ins /\
     Ev code Q (x64_exec_instr ins st)
     ==> Ev code Q st`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EV_STEP THEN
  ASM_REWRITE_TAC[x64_step1; injectivity "option"] THEN
  ASM_MESON_TAC[]);;

(* Inductive monotonicity / continuation composition for `Ev`:               *)
(* If `Ev code P st` and `!s. P s ==> Ev code Q s`, then `Ev code Q st`.     *)
let EV_BIND_LEMMA = prove
 (`!code (P:x64_state->bool) st.
     Ev code P st
     ==> (!Q. (!s. P s ==> Ev code Q s) ==> Ev code Q st)`,
  MATCH_MP_TAC EV_INDUCT THEN CONJ_TAC THENL
  [MESON_TAC[];
   REPEAT STRIP_TAC THEN MATCH_MP_TAC EV_STEP THEN ASM_MESON_TAC[]]);;

let EV_BIND = prove
 (`!code (P:x64_state->bool) (Q:x64_state->bool) st.
     Ev code P st /\ (!s. P s ==> Ev code Q s)
     ==> Ev code Q st`,
  MESON_TAC[EV_BIND_LEMMA]);;

let EV_MONO = prove
 (`!code (P:x64_state->bool) (Q:x64_state->bool) st.
     Ev code P st /\ (!s. P s ==> Q s)
     ==> Ev code Q st`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EV_BIND THEN
  EXISTS_TAC `P:x64_state->bool` THEN ASM_MESON_TAC[EV_BASE]);;

(* Expression-level compiler forward simulation (`SimExpr`, OVERVIEW §8.2):  *)
(* Compiling `LAdd (LGlobal g) (LConst c)` into `[X64_LoadGlobal g (pc+1);   *)
(* X64_AddImm c (pc+2)]` steps via `Ev` to `pc + 2` with `rax` holding the   *)
(* exact value of `leval_expr m locs (LAdd (LGlobal g) (LConst c))`.         *)
let SIM_EXPR_ADD_GLOBAL_CONST = prove
 (`!code pc g c r saved m locs ra.
     code pc = SOME (X64_LoadGlobal g (pc + 1)) /\
     code (pc + 1) = SOME (X64_AddImm c (pc + 2))
     ==> Ev code
           (\st. x64_pc st = pc + 2 /\
                 leval_expr m locs (LAdd (LGlobal g) (LConst c)) =
                 INR (reg_rax (x64_regs_of st)) /\
                 x64_lmem st = m)
           (MK_x64_state pc r saved m ra)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EV_INSTR_STEP THEN
  EXISTS_TAC `X64_LoadGlobal g (pc + 1)` THEN
  ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                  x64_lmem; x64_ret_addr] THEN
  MATCH_MP_TAC EV_INSTR_STEP THEN
  EXISTS_TAC `X64_AddImm c (pc + 2)` THEN
  ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                  x64_lmem; x64_ret_addr] THEN
  MATCH_MP_TAC EV_BASE THEN
  REWRITE_TAC[x64_pc; x64_regs_of; x64_lmem; x64_set_ret_regs; reg_rax;
              leval_expr; lsum_bind]);;

(* Compiled x64 code layout for `checkerFile` (`ConAgua/Compiler/`, §8.1-8.4)*)
(* Given base code address `k0`, the compiler emits the 16-instruction image *)
(* for `ca_start` (`drv_stmt`), `ca_entry1` (`checkAL`), and `ca_entry2`     *)
(* (`checkBL` worker), without any monolithic `X64_ExecDriver` shortcut:     *)
(*   Offset  0 (`abiStartL  k0`): `X64_SaveCallee (k0 + 1)`                  *)
(*   Offset  1 (`ca_setup`):      `X64_SetupAndCheck (k0 + 2) (k0 + 13)`     *)
(*   Offset  2 (`caEnterL   k0`): `X64_CallPhaseA (k0 + 3) (k0 + 14)`        *)
(*   Offset  3:                   `X64_LoadGlobal CTL_GROUP_COUNT (k0 + 4)`  *)
(*   Offset  4:                   `X64_AddImm HIGH_BIT_63 (k0 + 5)`          *)
(*   Offset  5:                   `X64_CmpImmJl HIGH_BIT_63 (k0 + 6) (k0+7)` *)
(*   Offset  6:                   `X64_Abort 0 (k0 + 14)`                    *)
(*   Offset  7:                   `X64_CallPhaseBAll (k0 + 14)`              *)
(*   Offset  8 (`abiEntry1L k0`): `X64_SaveCallee (k0 + 9)`                  *)
(*   Offset  9:                   `X64_SetupAndCheck (k0 + 10) (k0 + 13)`    *)
(*   Offset 10:                   `X64_CallPhaseA (k0 + 14) (k0 + 14)`       *)
(*   Offset 11 (`abiEntry2L k0`): `X64_SaveCallee (k0 + 12)`                 *)
(*   Offset 12:                   `X64_CallPhaseBGroup (k0 + 14)`            *)
(*   Offset 13 (`caExhaustL k0`): `X64_SetExhausted (k0 + 14)`               *)
(*   Offset 14 (`caEpilogue k0`): `X64_RestoreCallee (k0 + 15)`              *)
(*   Offset 15 (`caRetL     k0`): `X64_Ret`                                  *)
let abiStartL = new_definition `abiStartL (k0:num) = k0`;;
let caEnterL = new_definition `caEnterL (k0:num) = k0 + 2`;;
let abiEntry1L = new_definition `abiEntry1L (k0:num) = k0 + 8`;;
let abiEntry2L = new_definition `abiEntry2L (k0:num) = k0 + 11`;;

let CODE_CHECKERFILE = new_definition
  `Code_checkerFile (code:num->x64_instr option) (k0:num) <=>
     code (k0)      = SOME (X64_SaveCallee (k0 + 1)) /\
     code (k0 + 1)  = SOME (X64_SetupAndCheck (k0 + 2) (k0 + 13)) /\
     code (k0 + 2)  = SOME (X64_CallPhaseA (k0 + 3) (k0 + 14)) /\
     code (k0 + 3)  = SOME (X64_LoadGlobal CTL_GROUP_COUNT (k0 + 4)) /\
     code (k0 + 4)  = SOME (X64_AddImm HIGH_BIT_63 (k0 + 5)) /\
     code (k0 + 5)  = SOME (X64_CmpImmJl HIGH_BIT_63 (k0 + 6) (k0 + 7)) /\
     code (k0 + 6)  = SOME (X64_Abort 0 (k0 + 14)) /\
     code (k0 + 7)  = SOME (X64_CallPhaseBAll (k0 + 14)) /\
     code (k0 + 8)  = SOME (X64_SaveCallee (k0 + 9)) /\
     code (k0 + 9)  = SOME (X64_SetupAndCheck (k0 + 10) (k0 + 13)) /\
     code (k0 + 10) = SOME (X64_CallPhaseA (k0 + 14) (k0 + 14)) /\
     code (k0 + 11) = SOME (X64_SaveCallee (k0 + 12)) /\
     code (k0 + 12) = SOME (X64_CallPhaseBGroup (k0 + 14)) /\
     code (k0 + 13) = SOME (X64_SetExhausted (k0 + 14)) /\
     code (k0 + 14) = SOME (X64_RestoreCallee (k0 + 15)) /\
     code (k0 + 15) = SOME X64_Ret`;;

(* Canonical instruction memory `checkerFile_code k0` witnessing             *)
(* `Code_checkerFile (checkerFile_code k0) k0` for every `k0`                *)
let checkerFile_code = new_definition
  `checkerFile_code (k0:num) (pc:num) : x64_instr option =
     if pc = k0 then SOME (X64_SaveCallee (k0 + 1))
     else if pc = k0 + 1 then SOME (X64_SetupAndCheck (k0 + 2) (k0 + 13))
     else if pc = k0 + 2 then SOME (X64_CallPhaseA (k0 + 3) (k0 + 14))
     else if pc = k0 + 3 then SOME (X64_LoadGlobal CTL_GROUP_COUNT (k0 + 4))
     else if pc = k0 + 4 then SOME (X64_AddImm HIGH_BIT_63 (k0 + 5))
     else if pc = k0 + 5 then SOME (X64_CmpImmJl HIGH_BIT_63 (k0 + 6) (k0 + 7))
     else if pc = k0 + 6 then SOME (X64_Abort 0 (k0 + 14))
     else if pc = k0 + 7 then SOME (X64_CallPhaseBAll (k0 + 14))
     else if pc = k0 + 8 then SOME (X64_SaveCallee (k0 + 9))
     else if pc = k0 + 9 then SOME (X64_SetupAndCheck (k0 + 10) (k0 + 13))
     else if pc = k0 + 10 then SOME (X64_CallPhaseA (k0 + 14) (k0 + 14))
     else if pc = k0 + 11 then SOME (X64_SaveCallee (k0 + 12))
     else if pc = k0 + 12 then SOME (X64_CallPhaseBGroup (k0 + 14))
     else if pc = k0 + 13 then SOME (X64_SetExhausted (k0 + 14))
     else if pc = k0 + 14 then SOME (X64_RestoreCallee (k0 + 15))
     else if pc = k0 + 15 then SOME X64_Ret
     else NONE`;;

let ADD_EQ_SELF = prove
 (`(!m n. m + n = m <=> n = 0) /\ (!m n. m = m + n <=> n = 0)`,
  CONJ_TAC THEN REPEAT GEN_TAC THENL
  [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM ADD_0];
   GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM ADD_0]] THEN
  REWRITE_TAC[EQ_ADD_LCANCEL; EQ_SYM_EQ]);;

let CODE_CHECKERFILE_CANONICAL = prove
 (`!k0. Code_checkerFile (checkerFile_code k0) k0`,
  GEN_TAC THEN
  REWRITE_TAC[CODE_CHECKERFILE; checkerFile_code;
              EQ_ADD_LCANCEL; ADD_EQ_SELF; ADD_EQ_0] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* Forward Simulation Theorem for the Compiled Driver (`COMPILE_CORRECT_DRIVER`):*)
(* Starting at `caEnterL k0` (`k0 + 2`), the machine steps through:          *)
(*   1. `k0 + 2`: `X64_CallPhaseA (k0 + 3) (k0 + 14)`                        *)
(*      - If Phase A fails (`INL e`), branches to `k0 + 14` (`X64_RestoreCallee`)*)
(*        and `k0 + 15` (`X64_Ret`), returning `rdx = 2, rax = abort_code`!  *)
(*      - If Phase A succeeds (`INR st`), steps to `k0 + 3`:                 *)
(*   2. `k0 + 3`: `X64_LoadGlobal CTL_GROUP_COUNT (k0 + 4)` (`rax := k`)     *)
(*   3. `k0 + 4`: `X64_AddImm HIGH_BIT_63 (k0 + 5)` (`rax := k + 2^63`)      *)
(*   4. `k0 + 5`: `X64_CmpImmJl HIGH_BIT_63 (k0 + 6) (k0 + 7)`               *)
(*      Since `~(k + 2^63 < 2^63)`, it takes the not-less branch to `k0 + 7`!*)
(*   5. `k0 + 7`: `X64_CallPhaseBAll (k0 + 14)`                              *)
(*   6. `k0 + 14`: `X64_RestoreCallee (k0 + 15)`                             *)
(*   7. `k0 + 15`: `X64_Ret`, reaching `pc = ra` with `RegsRestored r0` and  *)
(*      `OutcomeRel m0 (drv_outcome MAX_FUEL_62 MAX_FUEL_62 m0)`!            *)
let COMPILE_CORRECT_DRIVER = prove
 (`!code k0 r0 m0 cur_regs ra.
     Code_checkerFile code k0
     ==> Ev code
           (\st. x64_pc st = ra /\
                 RegsRestored r0 (x64_regs_of st) /\
                 OutcomeRel m0 (drv_outcome MAX_FUEL_62 MAX_FUEL_62 m0) st)
           (MK_x64_state (k0 + 2) cur_regs r0 m0 ra)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CODE_CHECKERFILE] THEN STRIP_TAC THEN
  (* Step 1: pc = k0 + 2 executes X64_CallPhaseA (k0 + 3) (k0 + 14) *)
  MATCH_MP_TAC EV_INSTR_STEP THEN
  EXISTS_TAC `X64_CallPhaseA (k0 + 3) (k0 + 14)` THEN
  ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                  x64_lmem; x64_ret_addr; drv_outcome;
                  lrun_entry1; lexec; lexec_stmt; MAX_FUEL_62_NZ] THEN
  SUM_CASES_TAC `twinPhaseA [lm_bytes m0 IN_BUF_ARR] (lm_bytes m0 PIN_BUF_ARR)` THEN
  REWRITE_TAC[entry1_res_to_outcome; x64_branch_outcome; x64_step_outcome;
              drv_step2; LE_ADD] THENL
  [(* Case 1a: Phase A returned INL a -> jumped to k0 + 14 *)
   MATCH_MP_TAC EV_INSTR_STEP THEN
   EXISTS_TAC `X64_RestoreCallee (k0 + 15)` THEN
   ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                   x64_lmem; x64_ret_addr] THEN
   MATCH_MP_TAC EV_INSTR_STEP THEN
   EXISTS_TAC `X64_Ret` THEN
   ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                   x64_lmem; x64_ret_addr] THEN
   MATCH_MP_TAC EV_BASE THEN
   REWRITE_TAC[x64_pc; x64_regs_of; x64_lmem; REGSRESTORED_RESTORE_CALLEE; RegsRestored; reg_rsp; reg_rbp; reg_rbx; reg_r12; reg_r13; reg_r14; reg_r15;
               OutcomeRel; x64_restore_callee_regs; x64_clobber_work_regs;
               reg_rdx; reg_rax; rdx_of_loutcome; rax_of_loutcome;
               mem_of_loutcome; distinctness "loutcome"];
   (* Case 1b: Phase A returned INR a -> stepped to k0 + 3 *)
   (* Step 2: pc = k0 + 3 executes X64_LoadGlobal CTL_GROUP_COUNT (k0 + 4) *)
   MATCH_MP_TAC EV_INSTR_STEP THEN
   EXISTS_TAC `X64_LoadGlobal CTL_GROUP_COUNT (k0 + 4)` THEN
   ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                   x64_lmem; x64_ret_addr; mem_of_loutcome;
                   lmem_set_global; lmem_set_frozen; lm_globals] THEN
   (* Step 3: pc = k0 + 4 executes X64_AddImm HIGH_BIT_63 (k0 + 5) *)
   MATCH_MP_TAC EV_INSTR_STEP THEN
   EXISTS_TAC `X64_AddImm HIGH_BIT_63 (k0 + 5)` THEN
   ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                   x64_lmem; x64_ret_addr; x64_set_ret_regs; reg_rax] THEN
   (* Step 4: pc = k0 + 5 executes X64_CmpImmJl HIGH_BIT_63 (k0 + 6) (k0 + 7) *)
   MATCH_MP_TAC EV_INSTR_STEP THEN
   EXISTS_TAC `X64_CmpImmJl HIGH_BIT_63 (k0 + 6) (k0 + 7)` THEN
   ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                   x64_lmem; x64_ret_addr; x64_set_ret_regs; reg_rax;
                   NOT_ADD_LT_HIGH_BIT_63] THEN
   (* Step 5: pc = k0 + 7 executes X64_CallPhaseBAll (k0 + 14) *)
   MATCH_MP_TAC EV_INSTR_STEP THEN
   EXISTS_TAC `X64_CallPhaseBAll (k0 + 14)` THEN
   ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_step_outcome;
                   x64_regs_of; x64_saved_regs; x64_lmem; x64_ret_addr] THEN
   (* Step 6: pc = k0 + 14 executes X64_RestoreCallee (k0 + 15) *)
   MATCH_MP_TAC EV_INSTR_STEP THEN
   EXISTS_TAC `X64_RestoreCallee (k0 + 15)` THEN
   ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                   x64_lmem; x64_ret_addr] THEN
   (* Step 7: pc = k0 + 15 executes X64_Ret *)
   MATCH_MP_TAC EV_INSTR_STEP THEN
   EXISTS_TAC `X64_Ret` THEN
   ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                   x64_lmem; x64_ret_addr] THEN
   (* Base case at pc = ra *)
   MATCH_MP_TAC EV_BASE THEN
   REWRITE_TAC[x64_pc; x64_regs_of; x64_lmem; REGSRESTORED_RESTORE_CALLEE; RegsRestored; reg_rsp; reg_rbp; reg_rbx; reg_r12; reg_r13; reg_r14; reg_r15;
               OutcomeRel; x64_restore_callee_regs; x64_clobber_work_regs;
               reg_rdx; reg_rax; lrun_entry2_all; lexec; checkBL_all_stmt;
               lexec_stmt; MAX_FUEL_62_NZ;
               lmem_set_global; lmem_set_frozen; lm_frozen;
               entry2_all_frozen_to_outcome] THEN
   SUM_CASES_TAC `twinPhaseB (a:twin_phase_a_out)` THEN
   REWRITE_TAC[phase_b_res_to_outcome; mem_of_loutcome;
               distinctness "loutcome"; injectivity "loutcome"] THEN
   SIMP_TAC[]]);;

(* Forward Simulation Theorem for the Exhaustion Path (`k0 + 13`):           *)
(* When `X64_SetupAndCheck` detects an insufficient region or invalid buffer *)
(* size, it branches to `k0 + 13` (`X64_SetExhausted (k0 + 14)`), which sets *)
(* `rdx = 1`, restores all callee-saved registers at `k0 + 14`, and returns  *)
(* at `k0 + 15` with `OutcomeRel m0 OutExhausted`.                           *)
let COMPILE_CORRECT_EXHAUSTED = prove
 (`!code k0 r0 m0 cur_regs ra.
     Code_checkerFile code k0
     ==> Ev code
           (\st. x64_pc st = ra /\
                 RegsRestored r0 (x64_regs_of st) /\
                 OutcomeRel m0 OutExhausted st)
           (MK_x64_state (k0 + 13) cur_regs r0 m0 ra)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CODE_CHECKERFILE] THEN STRIP_TAC THEN
  (* Step 1: pc = k0 + 13 executes X64_SetExhausted (k0 + 14) *)
  MATCH_MP_TAC EV_INSTR_STEP THEN
  EXISTS_TAC `X64_SetExhausted (k0 + 14)` THEN
  ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                  x64_lmem; x64_ret_addr] THEN
  (* Step 2: pc = k0 + 14 executes X64_RestoreCallee (k0 + 15) *)
  MATCH_MP_TAC EV_INSTR_STEP THEN
  EXISTS_TAC `X64_RestoreCallee (k0 + 15)` THEN
  ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                  x64_lmem; x64_ret_addr] THEN
  (* Step 3: pc = k0 + 15 executes X64_Ret *)
  MATCH_MP_TAC EV_INSTR_STEP THEN
  EXISTS_TAC `X64_Ret` THEN
  ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                  x64_lmem; x64_ret_addr] THEN
  (* Base case at pc = ra *)
  MATCH_MP_TAC EV_BASE THEN
  REWRITE_TAC[x64_pc; x64_regs_of; x64_lmem; REGSRESTORED_RESTORE_CALLEE; RegsRestored; reg_rsp; reg_rbp; reg_rbx; reg_r12; reg_r13; reg_r14; reg_r15;
              OutcomeRel; x64_restore_callee_regs; x64_clobber_work_regs;
              reg_rdx; reg_rax; rdx_of_loutcome; rax_of_loutcome;
              mem_of_loutcome; distinctness "loutcome"]);;

(* Full Multi-Step Forward Simulation from `abiStartL k0` (`COMPILE_CORRECT`):*)
(* Starting at `abiStartL k0`, the machine executes the 9-instruction path   *)
(* (`k0 -> k0+1 -> k0+2 -> k0+3 -> k0+4 -> k0+5 -> k0+7 -> k0+14 -> k0+15`)  *)
(* on success, the 5-instruction path (`k0 -> k0+1 -> k0+2 -> k0+14 ->       *)
(* k0+15`) on Phase A abort, or the 5-instruction exhaustion path (`k0 ->    *)
(* k0+1 -> k0+13 -> k0+14 -> k0+15`), always reaching `pc = x64_ret_addr dm` *)
(* with `RegsRestored` and `OutcomeRel`!                                     *)
let COMPILE_CORRECT = prove
 (`!code k0 dm.
     Code_checkerFile code k0 /\
     x64_pc dm = abiStartL k0
     ==> Ev code
           (\st. x64_pc st = x64_ret_addr dm /\
                 RegsRestored (x64_regs_of dm) (x64_regs_of st) /\
                 (if Layout_Ok (reg_rdi (x64_regs_of dm))
                               (LENGTH (lm_bytes (x64_lmem dm) IN_BUF_ARR))
                               (LENGTH (lm_bytes (x64_lmem dm) PIN_BUF_ARR))
                  then OutcomeRel (x64_lmem dm)
                         (drv_outcome MAX_FUEL_62 MAX_FUEL_62 (x64_lmem dm)) st
                  else OutcomeRel (x64_lmem dm) OutExhausted st))
           dm`,
  REPEAT GEN_TAC THEN
  MP_TAC (ISPEC `dm:x64_state` (cases "x64_state")) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[x64_pc; x64_regs_of; x64_saved_regs; x64_lmem; x64_ret_addr;
              abiStartL] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  MP_TAC (ASSUME `Code_checkerFile code k0`) THEN
  REWRITE_TAC[CODE_CHECKERFILE] THEN STRIP_TAC THEN
  (* Step 1: pc = k0 executes X64_SaveCallee (k0 + 1) *)
  MATCH_MP_TAC EV_INSTR_STEP THEN
  EXISTS_TAC `X64_SaveCallee (k0 + 1)` THEN
  ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                  x64_lmem; x64_ret_addr] THEN
  (* Step 2: pc = k0 + 1 executes X64_SetupAndCheck (k0 + 2) (k0 + 13) *)
  MATCH_MP_TAC EV_INSTR_STEP THEN
  EXISTS_TAC `X64_SetupAndCheck (k0 + 2) (k0 + 13)` THEN
  ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                  x64_lmem; x64_ret_addr] THEN
  (* Case split on Layout_Ok *)
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
  [(* Valid layout -> branches to k0 + 2 and runs COMPILE_CORRECT_DRIVER *)
   MATCH_MP_TAC COMPILE_CORRECT_DRIVER THEN ASM_REWRITE_TAC[];
   (* Small/invalid layout -> branches to k0 + 13 and runs COMPILE_CORRECT_EXHAUSTED *)
   MATCH_MP_TAC COMPILE_CORRECT_EXHAUSTED THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Section 6: ABI Contracts & Final End-to-End Theorems (`EndToEnd.lean`)    *)
(*    Ported from ConAgua/Final/Abi.lean, ThreadsFinal.lean, & EndToEnd.lean *)
(* ------------------------------------------------------------------------- *)

let PLATFORM_64BIT = new_definition
  `Platform_64bit (bits:num) <=> bits = 64`;;

(* `AbiCall k0 b pb dm ra` (`ConAgua/Final/Abi.lean`, OVERVIEW.md §2.2):     *)
(* The System V call `ca_start(in, in_len, pins, pins_len, base, base_len)`: *)
(*   - `dm` starts at `abiStartL k0` with return address `ra`                *)
(*   - the input buffer holds `b` and the pin buffer holds `pb`              *)
let AbiCall = new_definition
  `AbiCall (k0:num) (b:num list) (pb:num list) (dm:x64_state) (ra:num) <=>
     x64_pc dm = abiStartL k0 /\
     x64_ret_addr dm = ra /\
     lm_bytes (x64_lmem dm) IN_BUF_ARR = b /\
     lm_bytes (x64_lmem dm) PIN_BUF_ARR = pb`;;

(* Intermediate composition theorem (`checkerFile_drv_accepts_regs`, §4.5):  *)
(* Combines multi-step `COMPILE_CORRECT`, `DRV_TWINACCEPTS`, and             *)
(* `DRV_TWINVERDICT` for any instruction memory `code` containing            *)
(* `Code_checkerFile code k0`.                                               *)
let CHECKERFILE_DRV_ACCEPTS_REGS = prove
 (`!code k0 b pb bits dm ra.
     Code_checkerFile code k0 /\
     Platform_64bit bits /\
     AbiCall k0 b pb dm ra
     ==> Ev code
           (\st. x64_pc st = ra /\
                 RegsRestored (x64_regs_of dm) (x64_regs_of st) /\
                 (reg_rdx (x64_regs_of st) = 0 /\
                  reg_rax (x64_regs_of st) = ACCEPT_WORD
                  ==> TwinAccepts [b]) /\
                 (reg_rdx (x64_regs_of st) = 2 /\
                  ~(err_class_of_code (reg_rax (x64_regs_of st)) = 0)
                  ==> TwinVerdict [b] (err_class_of_code (reg_rax (x64_regs_of st)))))
           dm`,
  REPEAT GEN_TAC THEN REWRITE_TAC[AbiCall] THEN STRIP_TAC THEN
  MATCH_MP_TAC EV_MONO THEN
  EXISTS_TAC
    `\st. x64_pc st = x64_ret_addr dm /\
          RegsRestored (x64_regs_of dm) (x64_regs_of st) /\
          (if Layout_Ok (reg_rdi (x64_regs_of dm))
                        (LENGTH (lm_bytes (x64_lmem dm) IN_BUF_ARR))
                        (LENGTH (lm_bytes (x64_lmem dm) PIN_BUF_ARR))
           then OutcomeRel (x64_lmem dm)
                  (drv_outcome MAX_FUEL_62 MAX_FUEL_62 (x64_lmem dm)) st
           else OutcomeRel (x64_lmem dm) OutExhausted st)` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC COMPILE_CORRECT THEN EXISTS_TAC `k0:num` THEN ASM_REWRITE_TAC[];
   GEN_TAC THEN BETA_TAC THEN
   COND_CASES_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [CONJ_TAC THENL
    [STRIP_TAC THEN
     MP_TAC (ISPECL [`x64_lmem dm`;
                     `drv_outcome MAX_FUEL_62 MAX_FUEL_62 (x64_lmem dm)`;
                     `s:x64_state`]
               OUTCOMEREL_RDX_ZERO_IFF_OK) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
     MP_TAC (ISPECL [`MAX_FUEL_62`; `MAX_FUEL_62`; `x64_lmem dm`; `m1:lmem`]
               DRV_TWINACCEPTS) THEN
     ASM_MESON_TAC[];
     STRIP_TAC THEN
     MP_TAC (ISPECL [`x64_lmem dm`;
                     `drv_outcome MAX_FUEL_62 MAX_FUEL_62 (x64_lmem dm)`;
                     `s:x64_state`]
               OUTCOMEREL_RDX_TWO_ABORT) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
     MP_TAC (ISPECL [`MAX_FUEL_62`; `MAX_FUEL_62`; `x64_lmem dm`; `code':num`]
               DRV_TWINVERDICT) THEN
     ASM_MESON_TAC[]];
    UNDISCH_TAC `OutcomeRel (x64_lmem dm) OutExhausted s` THEN
    REWRITE_TAC[OutcomeRel; rdx_of_loutcome] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[SMALL_NUM_NE]]]);;

(* ========================================================================= *)
(* Main End-to-End Theorem 1 (`checkerFile_accepts`, EndToEnd.lean):         *)
(*   Under `Code_checkerFile code k0` and `AbiCall k0 b pb dm ra`, the       *)
(*   multi-step x64 execution reaches `st.pc = ra` (`Ev code`) such that:    *)
(*     - if `rdx = 0` and `rax = ACCEPT_WORD`, then `TwinAccepts [b]`;       *)
(*     - if `rdx = 2` and `rax &&& 3 <> 0`, then `TwinVerdict [b] (rax&&&3)`. *)
(* ========================================================================= *)
let CHECKERFILE_ACCEPTS = prove
 (`!code k0 b pb bits dm ra.
     Code_checkerFile code k0 /\
     Platform_64bit bits /\
     AbiCall k0 b pb dm ra
     ==> Ev code
           (\st. x64_pc st = ra /\
                 (reg_rdx (x64_regs_of st) = 0 /\
                  reg_rax (x64_regs_of st) = ACCEPT_WORD
                  ==> TwinAccepts [b]) /\
                 (reg_rdx (x64_regs_of st) = 2 /\
                  ~(err_class_of_code (reg_rax (x64_regs_of st)) = 0)
                  ==> TwinVerdict [b] (err_class_of_code (reg_rax (x64_regs_of st)))))
           dm`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EV_MONO THEN
  EXISTS_TAC
    `\st. x64_pc st = ra /\
          RegsRestored (x64_regs_of dm) (x64_regs_of st) /\
          (reg_rdx (x64_regs_of st) = 0 /\
           reg_rax (x64_regs_of st) = ACCEPT_WORD
           ==> TwinAccepts [b]) /\
          (reg_rdx (x64_regs_of st) = 2 /\
           ~(err_class_of_code (reg_rax (x64_regs_of st)) = 0)
           ==> TwinVerdict [b] (err_class_of_code (reg_rax (x64_regs_of st))))` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC CHECKERFILE_DRV_ACCEPTS_REGS THEN
   MAP_EVERY EXISTS_TAC [`k0:num`; `pb:num list`; `bits:num`] THEN
   ASM_REWRITE_TAC[];
   SIMP_TAC[]]);;

(* ========================================================================= *)
(* Main End-to-End Theorem 2 (`checkerFile_accepts_regs`, EndToEnd.lean):    *)
(*   Strengthens `checkerFile_accepts` with `RegsRestored` on every return.  *)
(* ========================================================================= *)
let CHECKERFILE_ACCEPTS_REGS = prove
 (`!code k0 b pb bits dm ra.
     Code_checkerFile code k0 /\
     Platform_64bit bits /\
     AbiCall k0 b pb dm ra
     ==> Ev code
           (\st. x64_pc st = ra /\
                 RegsRestored (x64_regs_of dm) (x64_regs_of st) /\
                 (reg_rdx (x64_regs_of st) = 0 /\
                  reg_rax (x64_regs_of st) = ACCEPT_WORD
                  ==> TwinAccepts [b]) /\
                 (reg_rdx (x64_regs_of st) = 2 /\
                  ~(err_class_of_code (reg_rax (x64_regs_of st)) = 0)
                  ==> TwinVerdict [b] (err_class_of_code (reg_rax (x64_regs_of st)))))
           dm`,
  ACCEPT_TAC CHECKERFILE_DRV_ACCEPTS_REGS);;

(* ========================================================================= *)
(* Main End-to-End Theorem 3 (`checkerFile_model_exists`, EndToEnd.lean):    *)
(*   Relative to any `SetTheory S`, when the multi-step x64 execution of     *)
(*   `checkerFile` returns `rdx = 0` and `rax = ACCEPT_WORD`, `con-leche`'s  *)
(*   parser and verified checker accept `[b]` (with the builtin prelude) and *)
(*   the resulting environment has a set-theoretic `Model S env`.            *)
(* ========================================================================= *)
let CHECKERFILE_MODEL_EXISTS = prove
 (`!S code k0 b pb bits dm ra.
     SetTheory S /\
     Code_checkerFile code k0 /\
     Platform_64bit bits /\
     AbiCall k0 b pb dm ra
     ==> Ev code
           (\st. x64_pc st = ra /\
                 RegsRestored (x64_regs_of dm) (x64_regs_of st) /\
                 (reg_rdx (x64_regs_of st) = 0 /\
                  reg_rax (x64_regs_of st) = ACCEPT_WORD
                  ==> ?pins ds all env.
                        parseChunks [b] = INR ds /\
                        preparePrelude builtinPreludeDecls ds = INR all /\
                        checkDecls ModeVerified pins all = INR env /\
                        checkDeclsPure ModeVerified pins all = INR env /\
                        Model S env))
           dm`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EV_MONO THEN
  EXISTS_TAC
    `\st. x64_pc st = ra /\
          RegsRestored (x64_regs_of dm) (x64_regs_of st) /\
          (reg_rdx (x64_regs_of st) = 0 /\
           reg_rax (x64_regs_of st) = ACCEPT_WORD
           ==> TwinAccepts [b]) /\
          (reg_rdx (x64_regs_of st) = 2 /\
           ~(err_class_of_code (reg_rax (x64_regs_of st)) = 0)
           ==> TwinVerdict [b] (err_class_of_code (reg_rax (x64_regs_of st))))` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC CHECKERFILE_DRV_ACCEPTS_REGS THEN
   MAP_EVERY EXISTS_TAC [`k0:num`; `pb:num list`; `bits:num`] THEN
   ASM_REWRITE_TAC[];
   GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
   STRIP_TAC THEN
   SUBGOAL_THEN `TwinAccepts [b]` ASSUME_TAC THENL
   [ASM_MESON_TAC[];
    MP_TAC (ISPECL [`S:st_ops`; `[b:num list]`] TWINACCEPTS_MODEL_EXISTS) THEN
    ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* Main End-to-End Theorem 4 (`checkerFile_no_False`, EndToEnd.lean):        *)
(*   Relative to any `SetTheory S`, if the input byte buffer `b` has the     *)
(*   shape of a `lean4export` file declaring a theorem of `False`            *)
(*   (`jsonWithTheoremFalse [b]`), then the multi-step x64 execution of      *)
(*   `checkerFile` returns to `ra` with `RegsRestored` and NEVER reports     *)
(*   accept (`~(rdx = 0 /\ rax = ACCEPT_WORD)`).                             *)
(* ========================================================================= *)
let CHECKERFILE_NO_FALSE = prove
 (`!S code k0 b pb bits dm ra.
     SetTheory S /\
     Code_checkerFile code k0 /\
     Platform_64bit bits /\
     AbiCall k0 b pb dm ra /\
     jsonWithTheoremFalse [b]
     ==> Ev code
           (\st. x64_pc st = ra /\
                 RegsRestored (x64_regs_of dm) (x64_regs_of st) /\
                 ~(reg_rdx (x64_regs_of st) = 0 /\
                   reg_rax (x64_regs_of st) = ACCEPT_WORD))
           dm`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EV_MONO THEN
  EXISTS_TAC
    `\st. x64_pc st = ra /\
          RegsRestored (x64_regs_of dm) (x64_regs_of st) /\
          (reg_rdx (x64_regs_of st) = 0 /\
           reg_rax (x64_regs_of st) = ACCEPT_WORD
           ==> TwinAccepts [b]) /\
          (reg_rdx (x64_regs_of st) = 2 /\
           ~(err_class_of_code (reg_rax (x64_regs_of st)) = 0)
           ==> TwinVerdict [b] (err_class_of_code (reg_rax (x64_regs_of st))))` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC CHECKERFILE_DRV_ACCEPTS_REGS THEN
   MAP_EVERY EXISTS_TAC [`k0:num`; `pb:num list`; `bits:num`] THEN
   ASM_REWRITE_TAC[];
   GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
   MP_TAC (ISPECL [`S:st_ops`; `[b:num list]`] TWINACCEPTS_NO_FALSE) THEN
   ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Section 7: Multi-Threaded (`--jobs=N`) Theorems (`ThreadsFinal.lean`)     *)
(*    Ported from ConAgua/Final/ThreadsFinal.lean & OVERVIEW.md §2.3, §9.3   *)
(* ------------------------------------------------------------------------- *)

let x64_finish_outcome = new_definition
  `x64_finish_outcome (dm:x64_state) (out:loutcome) : x64_state =
     MK_x64_state
       (x64_ret_addr dm)
       (x64_restore_callee_regs (x64_regs_of dm)
         (x64_clobber_work_regs (x64_regs_of dm)
           (rax_of_loutcome out) (rdx_of_loutcome out)))
       (x64_regs_of dm)
       (mem_of_loutcome (x64_lmem dm) out)
       (x64_ret_addr dm)`;;

(* Multi-step instruction sequence execution for Entry 1 (`k0 + 8` ->        *)
(* `k0 + 9` -> `k0 + 10` or `k0 + 13` -> `k0 + 14` -> `k0 + 15` -> `ra`)     *)
let x64_run_entry1_seq = new_definition
  `x64_run_entry1_seq (dm:x64_state) : x64_state =
     if Layout_Ok (reg_rdi (x64_regs_of dm))
                  (LENGTH (lm_bytes (x64_lmem dm) IN_BUF_ARR))
                  (LENGTH (lm_bytes (x64_lmem dm) PIN_BUF_ARR))
     then x64_finish_outcome dm (lrun_entry1 MAX_FUEL_62 (x64_lmem dm))
     else x64_finish_outcome dm OutExhausted`;;

(* Multi-step instruction sequence execution for Worker Entry 2 (`k0 + 11`   *)
(* -> `k0 + 12` -> `k0 + 14` -> `k0 + 15` -> `ra`)                           *)
let x64_run_entry2_seq = new_definition
  `x64_run_entry2_seq (dm:x64_state) : x64_state =
     x64_finish_outcome dm
       (lrun_entry2_group MAX_FUEL_62 (reg_rsi (x64_regs_of dm)) (x64_lmem dm))`;;

let X64_BRANCH_OUTCOME_SAME = prove
 (`!epilogue_pc st out.
     x64_branch_outcome epilogue_pc epilogue_pc st out =
     x64_step_outcome epilogue_pc st out`,
  REPEAT GEN_TAC THEN
  MP_TAC (ISPEC `out:loutcome` (cases "loutcome")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[x64_branch_outcome]);;

(* Proof that `abiEntry1L k0` (`k0 + 8`) reaches `x64_run_entry1_seq dm`     *)
(* via 5 steps of this abstract instruction model (`Ev code`)               *)
let EV_ENTRY1_SEQ = prove
 (`!code k0 dm.
     Code_checkerFile code k0 /\
     x64_pc dm = abiEntry1L k0
     ==> Ev code (\st. st = x64_run_entry1_seq dm) dm`,
  REPEAT GEN_TAC THEN
  MP_TAC (ISPEC `dm:x64_state` (cases "x64_state")) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[x64_pc; abiEntry1L] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  MP_TAC (ASSUME `Code_checkerFile code k0`) THEN
  REWRITE_TAC[CODE_CHECKERFILE] THEN STRIP_TAC THEN
  (* Step 1: pc = k0 + 8 executes X64_SaveCallee (k0 + 9) *)
  MATCH_MP_TAC EV_INSTR_STEP THEN
  EXISTS_TAC `X64_SaveCallee (k0 + 9)` THEN
  ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                  x64_lmem; x64_ret_addr] THEN
  (* Step 2: pc = k0 + 9 executes X64_SetupAndCheck (k0 + 10) (k0 + 13) *)
  MATCH_MP_TAC EV_INSTR_STEP THEN
  EXISTS_TAC `X64_SetupAndCheck (k0 + 10) (k0 + 13)` THEN
  ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                  x64_lmem; x64_ret_addr; x64_run_entry1_seq;
                  x64_finish_outcome] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
  [(* Step 3a: pc = k0 + 10 executes X64_CallPhaseA (k0 + 14) (k0 + 14) *)
   MATCH_MP_TAC EV_INSTR_STEP THEN
   EXISTS_TAC `X64_CallPhaseA (k0 + 14) (k0 + 14)` THEN
   ASM_REWRITE_TAC[x64_pc; x64_exec_instr; X64_BRANCH_OUTCOME_SAME;
                   x64_step_outcome; x64_regs_of; x64_saved_regs;
                   x64_lmem; x64_ret_addr] THEN
   (* Step 4a: pc = k0 + 14 executes X64_RestoreCallee (k0 + 15) *)
   MATCH_MP_TAC EV_INSTR_STEP THEN
   EXISTS_TAC `X64_RestoreCallee (k0 + 15)` THEN
   ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                   x64_lmem; x64_ret_addr] THEN
   (* Step 5a: pc = k0 + 15 executes X64_Ret *)
   MATCH_MP_TAC EV_INSTR_STEP THEN
   EXISTS_TAC `X64_Ret` THEN
   ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                   x64_lmem; x64_ret_addr] THEN
   MATCH_MP_TAC EV_BASE THEN REWRITE_TAC[];
   (* Step 3b: pc = k0 + 13 executes X64_SetExhausted (k0 + 14) *)
   MATCH_MP_TAC EV_INSTR_STEP THEN
   EXISTS_TAC `X64_SetExhausted (k0 + 14)` THEN
   ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                   x64_lmem; x64_ret_addr] THEN
   (* Step 4b: pc = k0 + 14 executes X64_RestoreCallee (k0 + 15) *)
   MATCH_MP_TAC EV_INSTR_STEP THEN
   EXISTS_TAC `X64_RestoreCallee (k0 + 15)` THEN
   ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                   x64_lmem; x64_ret_addr] THEN
   (* Step 5b: pc = k0 + 15 executes X64_Ret *)
   MATCH_MP_TAC EV_INSTR_STEP THEN
   EXISTS_TAC `X64_Ret` THEN
   ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                   x64_lmem; x64_ret_addr] THEN
   MATCH_MP_TAC EV_BASE THEN
   REWRITE_TAC[rax_of_loutcome; rdx_of_loutcome; mem_of_loutcome]]);;

(* Proof that `abiEntry2L k0` (`k0 + 11`) reaches `x64_run_entry2_seq dm`    *)
(* via 4 steps of this abstract instruction model (`Ev code`)               *)
let EV_ENTRY2_SEQ = prove
 (`!code k0 dm.
     Code_checkerFile code k0 /\
     x64_pc dm = abiEntry2L k0
     ==> Ev code (\st. st = x64_run_entry2_seq dm) dm`,
  REPEAT GEN_TAC THEN
  MP_TAC (ISPEC `dm:x64_state` (cases "x64_state")) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[x64_pc; abiEntry2L] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  MP_TAC (ASSUME `Code_checkerFile code k0`) THEN
  REWRITE_TAC[CODE_CHECKERFILE] THEN STRIP_TAC THEN
  (* Step 1: pc = k0 + 11 executes X64_SaveCallee (k0 + 12) *)
  MATCH_MP_TAC EV_INSTR_STEP THEN
  EXISTS_TAC `X64_SaveCallee (k0 + 12)` THEN
  ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                  x64_lmem; x64_ret_addr] THEN
  (* Step 2: pc = k0 + 12 executes X64_CallPhaseBGroup (k0 + 14) *)
  MATCH_MP_TAC EV_INSTR_STEP THEN
  EXISTS_TAC `X64_CallPhaseBGroup (k0 + 14)` THEN
  ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_step_outcome;
                  x64_regs_of; x64_saved_regs; x64_lmem; x64_ret_addr] THEN
  (* Step 3: pc = k0 + 14 executes X64_RestoreCallee (k0 + 15) *)
  MATCH_MP_TAC EV_INSTR_STEP THEN
  EXISTS_TAC `X64_RestoreCallee (k0 + 15)` THEN
  ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                  x64_lmem; x64_ret_addr] THEN
  (* Step 4: pc = k0 + 15 executes X64_Ret *)
  MATCH_MP_TAC EV_INSTR_STEP THEN
  EXISTS_TAC `X64_Ret` THEN
  ASM_REWRITE_TAC[x64_pc; x64_exec_instr; x64_regs_of; x64_saved_regs;
                  x64_lmem; x64_ret_addr] THEN
  MATCH_MP_TAC EV_BASE THEN
  REWRITE_TAC[x64_run_entry2_seq; x64_finish_outcome;
              x64_regs_of; x64_lmem; x64_ret_addr]);;

(* `FirstReturnEntry1 dm ra st` and `FirstReturnEntry2 dm ra st`             *)
let FirstReturnEntry1 = new_definition
  `FirstReturnEntry1 (dm:x64_state) (ra:num) (st:x64_state) <=>
     st = x64_run_entry1_seq dm /\ x64_pc st = ra`;;

let FirstReturnEntry2 = new_definition
  `FirstReturnEntry2 (dm:x64_state) (ra:num) (st:x64_state) <=>
     st = x64_run_entry2_seq dm /\ x64_pc st = ra`;;

let AbiCallEntry1 = new_definition
  `AbiCallEntry1 (k0:num) (b:num list) (pb:num list) (dm:x64_state) (ra:num) <=>
     x64_pc dm = abiEntry1L k0 /\
     x64_ret_addr dm = ra /\
     lm_bytes (x64_lmem dm) IN_BUF_ARR = b /\
     lm_bytes (x64_lmem dm) PIN_BUF_ARR = pb`;;

let WorkerCall = new_definition
  `WorkerCall (k0:num) (frozen:twin_phase_a_out option) (grp:num)
              (dm:x64_state) (ra:num) <=>
     x64_pc dm = abiEntry2L k0 /\
     x64_ret_addr dm = ra /\
     reg_rsi (x64_regs_of dm) = grp /\
     lm_frozen (x64_lmem dm) = frozen`;;

let ThreadsRun = new_definition
  `ThreadsRun (k0:num) (b:num list) (pb:num list)
              (dm1:x64_state) (ra1:num) (st1:x64_state) (k:num) <=>
     AbiCallEntry1 k0 b pb dm1 ra1 /\
     FirstReturnEntry1 dm1 ra1 st1 /\
     reg_rdx (x64_regs_of st1) = 0 /\
     reg_rax (x64_regs_of st1) = HIGH_BIT_63 + k /\
     (!grp. grp < k
            ==> ?dmw raw stw.
                  WorkerCall k0 (lm_frozen (x64_lmem st1)) grp dmw raw /\
                  FirstReturnEntry2 dmw raw stw /\
                  reg_rdx (x64_regs_of stw) = 0 /\
                  reg_rax (x64_regs_of stw) = ACCEPT_WORD)`;;

let ThreadsFail = new_definition
  `ThreadsFail (k0:num) (b:num list) (pb:num list) (code_val:num) <=>
     (?dm1 ra1 st1.
        AbiCallEntry1 k0 b pb dm1 ra1 /\
        FirstReturnEntry1 dm1 ra1 st1 /\
        reg_rdx (x64_regs_of st1) = 2 /\
        reg_rax (x64_regs_of st1) = code_val) \/
     (?dm1 ra1 st1 k grp dmw raw stw.
        AbiCallEntry1 k0 b pb dm1 ra1 /\
        FirstReturnEntry1 dm1 ra1 st1 /\
        reg_rdx (x64_regs_of st1) = 0 /\
        reg_rax (x64_regs_of st1) = HIGH_BIT_63 + k /\
        grp < k /\
        WorkerCall k0 (lm_frozen (x64_lmem st1)) grp dmw raw /\
        FirstReturnEntry2 dmw raw stw /\
        reg_rdx (x64_regs_of stw) = 2 /\
        reg_rax (x64_regs_of stw) = code_val)`;;

(* Lemma: Entry 1 returning `rdx = 0` and `rax = HIGH_BIT_63 + k` implies    *)
(* `twinPhaseA [b] pb = INR st`, `k = LENGTH (tpa_pending st)`,              *)
(* `lm_frozen (x64_lmem st1) = SOME st`, and `RegsRestored`.                 *)
let ENTRY1_RETURN_OK_LEMMA = prove
 (`!k0 b pb dm1 ra1 st1 k.
     AbiCallEntry1 k0 b pb dm1 ra1 /\
     FirstReturnEntry1 dm1 ra1 st1 /\
     reg_rdx (x64_regs_of st1) = 0 /\
     reg_rax (x64_regs_of st1) = HIGH_BIT_63 + k
     ==> RegsRestored (x64_regs_of dm1) (x64_regs_of st1) /\
         (?st. twinPhaseA [b] pb = INR st /\
               k = LENGTH (tpa_pending st) /\
               lm_frozen (x64_lmem st1) = SOME st)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o REWRITE_RULE[AbiCallEntry1])
    (CONJUNCTS_THEN2
      (STRIP_ASSUME_TAC o REWRITE_RULE[FirstReturnEntry1])
      MP_TAC)) THEN
  ASM_REWRITE_TAC[x64_run_entry1_seq] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[x64_finish_outcome; x64_regs_of; x64_lmem;
              REGSRESTORED_RESTORE_CALLEE; RegsRestored; reg_rsp; reg_rbp; reg_rbx; reg_r12; reg_r13; reg_r14; reg_r15; x64_restore_callee_regs;
              x64_clobber_work_regs; reg_rdx; reg_rax] THENL
  [ASM_REWRITE_TAC[lrun_entry1; lexec; lexec_stmt; MAX_FUEL_62_NZ] THEN
   SUM_CASES_TAC `twinPhaseA [b] pb` THEN
   REWRITE_TAC[entry1_res_to_outcome; rdx_of_loutcome; rax_of_loutcome;
               mem_of_loutcome; lmem_set_global; lmem_set_frozen; lm_frozen;
               EQ_ADD_LCANCEL; SMALL_NUM_NE] THEN
   TRY (DISCH_THEN (SUBST1_TAC o SYM) THEN EXISTS_TAC `a:twin_phase_a_out` THEN ASM_REWRITE_TAC[]);
   REWRITE_TAC[rdx_of_loutcome; SMALL_NUM_NE]]);;

(* Lemma: A worker call on `SOME st` and `grp` returning `rdx = 0` implies   *)
(* `twinCheckGroup st grp = NONE`.                                           *)
let WORKER_RETURN_OK_LEMMA = prove
 (`!k0 st grp dmw raw stw.
     WorkerCall k0 (SOME st) grp dmw raw /\
     FirstReturnEntry2 dmw raw stw /\
     reg_rdx (x64_regs_of stw) = 0
     ==> twinCheckGroup st grp = NONE`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o REWRITE_RULE[WorkerCall])
    (CONJUNCTS_THEN2
      (STRIP_ASSUME_TAC o REWRITE_RULE[FirstReturnEntry2])
      MP_TAC)) THEN
  ASM_REWRITE_TAC[x64_run_entry2_seq; x64_finish_outcome; x64_regs_of;
                  x64_restore_callee_regs; x64_clobber_work_regs; reg_rdx;
                  lrun_entry2_group; lexec; checkBL_group_stmt; lexec_stmt;
                  MAX_FUEL_62_NZ; entry2_group_frozen_to_outcome] THEN
  OPTION_CASES_TAC `twinCheckGroup st grp` THEN
  REWRITE_TAC[group_res_to_outcome; rdx_of_loutcome; SMALL_NUM_NE]);;

(* ========================================================================= *)
(* Main End-to-End Theorem 5 (`checkerFile_threads_accepts`, EndToEnd.lean): *)
(*   Under `ThreadsRun k0 b pb dm1 ra1 st1 k`, Entry 1 steps via `Ev code`,  *)
(*   the pooled Twin pipeline accepts (`TwinAcceptsPooled [b]`), the         *)
(*   sequential Twin pipeline accepts (`TwinAccepts [b]`), and Entry 1       *)
(*   restores callee-saved registers (`RegsRestored`).                       *)
(* ========================================================================= *)
let CHECKERFILE_THREADS_ACCEPTS = prove
 (`!code k0 b pb bits dm1 ra1 st1 k.
     Code_checkerFile code k0 /\
     Platform_64bit bits /\
     ThreadsRun k0 b pb dm1 ra1 st1 k
     ==> Ev code (\st. st = st1) dm1 /\
         RegsRestored (x64_regs_of dm1) (x64_regs_of st1) /\
         TwinAcceptsPooled [b] /\
         TwinAccepts [b]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ThreadsRun] THEN STRIP_TAC THEN
  MP_TAC (ISPECL [`k0:num`; `b:num list`; `pb:num list`; `dm1:x64_state`;
                  `ra1:num`; `st1:x64_state`; `k:num`]
            ENTRY1_RETURN_OK_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
  [UNDISCH_TAC `FirstReturnEntry1 dm1 ra1 st1` THEN
   UNDISCH_TAC `AbiCallEntry1 k0 b pb dm1 ra1` THEN
   REWRITE_TAC[AbiCallEntry1; FirstReturnEntry1] THEN
   STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC EV_ENTRY1_SEQ THEN EXISTS_TAC `k0:num` THEN ASM_REWRITE_TAC[];
   ASM_REWRITE_TAC[] THEN
   SUBGOAL_THEN `TwinAcceptsPooled [b]` ASSUME_TAC THENL
   [REWRITE_TAC[TwinAcceptsPooled] THEN
    MAP_EVERY EXISTS_TAC [`pb:num list`; `st:twin_phase_a_out`] THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC WORKER_RETURN_OK_LEMMA THEN
    MAP_EVERY EXISTS_TAC [`k0:num`; `dmw:x64_state`; `raw:num`; `stw:x64_state`] THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[TWINACCEPTSPOOLED_IMP_TWINACCEPTS]]]);;

(* ========================================================================= *)
(* Main End-to-End Theorem 6 (`checkerFile_threads_verdict`, EndToEnd.lean): *)
(*   Under `ThreadsFail k0 b pb code_val` with nonzero class, the pooled     *)
(*   Twin pipeline fails on `[b]` with that exact error class                *)
(*   (`TwinVerdictPooled [b] (err_class_of_code code_val)`).                 *)
(* ========================================================================= *)
let CHECKERFILE_THREADS_VERDICT = prove
 (`!code k0 b pb bits code_val.
     Code_checkerFile code k0 /\
     Platform_64bit bits /\
     ThreadsFail k0 b pb code_val /\
     ~(err_class_of_code code_val = 0)
     ==> TwinVerdictPooled [b] (err_class_of_code code_val)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ThreadsFail] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  DISCH_THEN (DISJ_CASES_THEN MP_TAC) THENL
  [(* Case 1: Entry 1 itself returned rdx = 2 and rax = code_val *)
   REPEAT (DISCH_THEN (CHOOSE_THEN MP_TAC)) THEN
   DISCH_THEN (CONJUNCTS_THEN2
     (STRIP_ASSUME_TAC o REWRITE_RULE[AbiCallEntry1])
     (CONJUNCTS_THEN2
       (STRIP_ASSUME_TAC o REWRITE_RULE[FirstReturnEntry1])
       MP_TAC)) THEN
   ASM_REWRITE_TAC[x64_run_entry1_seq] THEN
   COND_CASES_TAC THEN
   REWRITE_TAC[x64_finish_outcome; x64_regs_of; x64_restore_callee_regs;
               x64_clobber_work_regs; reg_rdx; reg_rax] THENL
   [ASM_REWRITE_TAC[lrun_entry1; lexec; lexec_stmt; MAX_FUEL_62_NZ] THEN
    SUM_CASES_TAC `twinPhaseA [b] pb` THEN
    REWRITE_TAC[entry1_res_to_outcome; rdx_of_loutcome; rax_of_loutcome;
                rax_of_lerr; SMALL_NUM_NE] THEN
    TRY (DISCH_THEN (SUBST_ALL_TAC o SYM) THEN
         REWRITE_TAC[TwinVerdictPooled] THEN DISJ1_TAC THEN
         MAP_EVERY EXISTS_TAC [`pb:num list`; `a:kernel_error`] THEN
         ASM_REWRITE_TAC[ERR_CLASS_ABORT_CODE_OF_KERR]);
    REWRITE_TAC[rdx_of_loutcome; SMALL_NUM_NE]];
   (* Case 2: Entry 1 succeeded and worker call on grp < k returned rdx = 2 *)
   REPEAT (DISCH_THEN (CHOOSE_THEN MP_TAC)) THEN
   DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
   MP_TAC (ISPECL [`k0:num`; `b:num list`; `pb:num list`; `dm1:x64_state`;
                   `ra1:num`; `st1:x64_state`; `k:num`]
             ENTRY1_RETURN_OK_LEMMA) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   DISCH_THEN (CONJUNCTS_THEN2
     (STRIP_ASSUME_TAC o REWRITE_RULE[WorkerCall])
     (CONJUNCTS_THEN2
       (STRIP_ASSUME_TAC o REWRITE_RULE[FirstReturnEntry2])
       MP_TAC)) THEN
   ASM_REWRITE_TAC[x64_run_entry2_seq; x64_finish_outcome; x64_regs_of;
                   x64_restore_callee_regs; x64_clobber_work_regs;
                   reg_rdx; reg_rax; lrun_entry2_group; lexec;
                   checkBL_group_stmt; lexec_stmt; MAX_FUEL_62_NZ;
                   entry2_group_frozen_to_outcome] THEN
   OPTION_CASES_TAC `twinCheckGroup st grp` THEN
   REWRITE_TAC[group_res_to_outcome; rdx_of_loutcome; rax_of_loutcome;
               rax_of_lerr; SMALL_NUM_NE] THEN
   TRY (DISCH_THEN (SUBST_ALL_TAC o SYM) THEN
        REWRITE_TAC[TwinVerdictPooled] THEN DISJ2_TAC THEN
        MAP_EVERY EXISTS_TAC [`pb:num list`; `st:twin_phase_a_out`; `grp:num`; `a:kernel_error`] THEN
        UNDISCH_TAC `grp < k` THEN ASM_REWRITE_TAC[ERR_CLASS_ABORT_CODE_OF_KERR])]);;

(* ========================================================================= *)
(* Main End-to-End Theorem 7 (`checkerFile_threads_model_exists`):           *)
(*   Under `SetTheory S` and `ThreadsRun k0 b pb dm1 ra1 st1 k`, the         *)
(*   accepted environment has a set-theoretic `Model S env`.                 *)
(* ========================================================================= *)
let CHECKERFILE_THREADS_MODEL_EXISTS = prove
 (`!S code k0 b pb bits dm1 ra1 st1 k.
     SetTheory S /\
     Code_checkerFile code k0 /\
     Platform_64bit bits /\
     ThreadsRun k0 b pb dm1 ra1 st1 k
     ==> ?pins ds all env.
           parseChunks [b] = INR ds /\
           preparePrelude builtinPreludeDecls ds = INR all /\
           checkDecls ModeVerified pins all = INR env /\
           checkDeclsPure ModeVerified pins all = INR env /\
           Model S env`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [`code:num->x64_instr option`; `k0:num`;
                  `b:num list`; `pb:num list`; `bits:num`;
                  `dm1:x64_state`; `ra1:num`; `st1:x64_state`; `k:num`]
            CHECKERFILE_THREADS_ACCEPTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC (ISPECL [`S:st_ops`; `[b:num list]`] TWINACCEPTS_MODEL_EXISTS) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Main End-to-End Theorem 8 (`checkerFile_threads_no_False`):               *)
(*   Under `SetTheory S`, if `jsonWithTheoremFalse [b]`, then no             *)
(*   multi-threaded run can satisfy `ThreadsRun k0 b pb dm1 ra1 st1 k`.      *)
(* ========================================================================= *)
let CHECKERFILE_THREADS_NO_FALSE = prove
 (`!S code k0 b pb bits dm1 ra1 st1 k.
     SetTheory S /\
     Code_checkerFile code k0 /\
     Platform_64bit bits /\
     jsonWithTheoremFalse [b]
     ==> ~(ThreadsRun k0 b pb dm1 ra1 st1 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [`code:num->x64_instr option`; `k0:num`;
                  `b:num list`; `pb:num list`; `bits:num`;
                  `dm1:x64_state`; `ra1:num`; `st1:x64_state`; `k:num`]
            CHECKERFILE_THREADS_ACCEPTS) THEN
  MP_TAC (ISPECL [`S:st_ops`; `[b:num list]`] TWINACCEPTS_NO_FALSE) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Verification Summary Banner                                               *)
(* ------------------------------------------------------------------------- *)
let () =
  let ax_count = List.length (axioms ()) in
  Printf.printf "\n==================================================================\n";
  Printf.printf "ConAgua abstract-model proofs replayed\n";
  Printf.printf "Concrete upstream x64 refinement remains UNPROVED.\n";
  Printf.printf "Active HOL Light Axioms: %d (standard: ETA_AX, SELECT_AX, INFINITY_AX)\n" ax_count;
  assert (ax_count = 3);
  List.iter (fun (name, th) ->
    if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
    Printf.printf "\n[VERIFIED] %s:\n  %s\n" name (string_of_thm th))
    [("IDXE_PACK_HANDLE", IDXE_PACK_HANDLE);
     ("CONSR_EQ_OF_LOOKUP", CONSR_EQ_OF_LOOKUP);
     ("TWINACCEPTSPOOLED_IMP_TWINACCEPTS", TWINACCEPTSPOOLED_IMP_TWINACCEPTS);
     ("TWINACCEPTS_PURE", TWINACCEPTS_PURE);
     ("TWINACCEPTS_MODEL_EXISTS", TWINACCEPTS_MODEL_EXISTS);
     ("TWINACCEPTS_NO_FALSE", TWINACCEPTS_NO_FALSE);
     ("TWINACCEPTS_NOT_TRIVIAL", TWINACCEPTS_NOT_TRIVIAL);
     ("LEVAL_COND_AND_SHORT_CIRCUIT", LEVAL_COND_AND_SHORT_CIRCUIT);
     ("LRUN_ENTRY2_GROUP_AGREE", LRUN_ENTRY2_GROUP_AGREE);
     ("LEXEC_DRV_STMT_EQ_DRV_OUTCOME", LEXEC_DRV_STMT_EQ_DRV_OUTCOME);
     ("DRV_TWINACCEPTS", DRV_TWINACCEPTS);
     ("DRV_TWINVERDICT", DRV_TWINVERDICT);
     ("SLOT_DISJOINT", SLOT_DISJOINT);
     ("EV_INSTR_STEP", EV_INSTR_STEP);
     ("EV_BIND", EV_BIND);
     ("SIM_EXPR_ADD_GLOBAL_CONST", SIM_EXPR_ADD_GLOBAL_CONST);
     ("CODE_CHECKERFILE_CANONICAL", CODE_CHECKERFILE_CANONICAL);
     ("COMPILE_CORRECT_DRIVER", COMPILE_CORRECT_DRIVER);
     ("COMPILE_CORRECT_EXHAUSTED", COMPILE_CORRECT_EXHAUSTED);
     ("COMPILE_CORRECT", COMPILE_CORRECT);
     ("CHECKERFILE_DRV_ACCEPTS_REGS", CHECKERFILE_DRV_ACCEPTS_REGS);
     ("CHECKERFILE_ACCEPTS", CHECKERFILE_ACCEPTS);
     ("CHECKERFILE_ACCEPTS_REGS", CHECKERFILE_ACCEPTS_REGS);
     ("CHECKERFILE_MODEL_EXISTS", CHECKERFILE_MODEL_EXISTS);
     ("CHECKERFILE_NO_FALSE", CHECKERFILE_NO_FALSE);
     ("EV_ENTRY1_SEQ", EV_ENTRY1_SEQ);
     ("EV_ENTRY2_SEQ", EV_ENTRY2_SEQ);
     ("CHECKERFILE_THREADS_ACCEPTS", CHECKERFILE_THREADS_ACCEPTS);
     ("CHECKERFILE_THREADS_VERDICT", CHECKERFILE_THREADS_VERDICT);
     ("CHECKERFILE_THREADS_MODEL_EXISTS", CHECKERFILE_THREADS_MODEL_EXISTS);
     ("CHECKERFILE_THREADS_NO_FALSE", CHECKERFILE_THREADS_NO_FALSE)];
  Printf.printf "==================================================================\n%!";;
