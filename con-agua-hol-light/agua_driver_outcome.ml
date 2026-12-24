(* ========================================================================= *)
(* agua_driver_outcome.ml: Faithful HOL Light port of                        *)
(* `AguaLDriverOutcome.v`, `AguaLDriverErrorObservation.v`,                  *)
(* `AguaLAbortClass.v`, and `AguaLDriverAbortClass.v` over genuine           *)
(* fixed-width `word64`, `x64_state`, `l_result`, and `l_error`.             *)
(*                                                                           *)
(* Proves multi-result -> scalar outcome refinement, frame preservation,     *)
(* two-phase driver error characterization, abort tag classification         *)
(* (discharging `OutOfFuel` / `OutOfBounds` / `NoFunction` on nonzero tag),  *)
(* and direct bridge to `X64_elf_call.checker_exit_code` (exit 1 or 2).      *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats.                                                      *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open X64_compiler_bin;;
open Agua_l_syntax;;
open X64_elf_call;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Error codes, plain errors, and scalar driver outcomes             *)
(* (`AguaLStatementContract.v` + `AguaLDriverOutcome.v`)                     *)
(* ------------------------------------------------------------------------- *)
let l_error_code = new_recursive_definition l_error_RECURSION
 `(l_error_code LErr_OutOfFuel = W64 0) /\
  (l_error_code LErr_OutOfBounds = W64 0) /\
  (!f. l_error_code (LErr_NoFunction f) = W64 0) /\
  (!c. l_error_code (LErr_Aborted c) = c)`;;

let l_plain_error = new_definition
 `l_plain_error e <=> ~(e = LErr_OutOfFuel) /\ l_error_code e = W64 0`;;

let l_hd0 = new_recursive_definition list_RECURSION
 `(l_hd0 [] = W64 0) /\
  (!x xs. l_hd0 (CONS x xs) = x)`;;

let l_scalar_result = new_definition
 `l_scalar_result r = l_map_result (\vm. (l_hd0 (FST vm), SND vm)) r`;;

let l_program_outcome_rel = new_recursive_definition l_result_RECURSION
 `(!nres (mem_rel:l_mem->(word64->(byte8)option)->bool) vm d.
     l_program_outcome_rel nres mem_rel (LOk vm) d <=>
       x64_regs d RDX = W64 0 /\
       LENGTH (FST vm) = nres /\
       (0 < nres ==> x64_regs d RAX = l_hd0 (FST vm)) /\
       mem_rel (SND vm) (x64_dmem d)) /\
  (!nres (mem_rel:l_mem->(word64->(byte8)option)->bool) e d.
     l_program_outcome_rel nres mem_rel (LError e) d <=>
       ~(e = LErr_OutOfFuel) /\
       x64_regs d RDX = W64 2 /\
       x64_regs d RAX = l_error_code e)`;;

let l_program_outcome = new_definition
 `l_program_outcome nres mem_rel r d <=>
    x64_regs d RDX = W64 1 \/ l_program_outcome_rel nres mem_rel r d`;;

let l_scalar_outcome_rel = new_recursive_definition l_result_RECURSION
 `(!(mem_rel:l_mem->(word64->(byte8)option)->bool) vm d.
     l_scalar_outcome_rel mem_rel (LOk vm) d <=>
       x64_regs d RDX = W64 0 /\
       x64_regs d RAX = FST vm /\
       mem_rel (SND vm) (x64_dmem d)) /\
  (!(mem_rel:l_mem->(word64->(byte8)option)->bool) e d.
     l_scalar_outcome_rel mem_rel (LError e) d <=>
       ~(e = LErr_OutOfFuel) /\
       x64_regs d RDX = W64 2 /\
       x64_regs d RAX = l_error_code e)`;;

let l_scalar_outcome = new_definition
 `l_scalar_outcome mem_rel r d <=>
    x64_regs d RDX = W64 1 \/ l_scalar_outcome_rel mem_rel r d`;;

let L_PLAIN_BOUNDS = prove
 (`l_plain_error LErr_OutOfBounds`,
  REWRITE_TAC[l_plain_error; l_error_code; distinctness "l_error"]);;

let L_PLAIN_MISSING = prove
 (`!f. l_plain_error (LErr_NoFunction f)`,
  GEN_TAC THEN REWRITE_TAC[l_plain_error; l_error_code; distinctness "l_error"]);;

let L_PLAIN_ABORT = prove
 (`!v. l_plain_error (LErr_Aborted v) <=> v = W64 0`,
  GEN_TAC THEN REWRITE_TAC[l_plain_error; l_error_code; distinctness "l_error"]);;

let PROGRAM_SCALAR_OUTCOME = prove
 (`!nres mem_rel r d.
     0 < nres /\ l_program_outcome nres mem_rel r d ==>
     l_scalar_outcome mem_rel (l_scalar_result r) d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[l_program_outcome; l_scalar_outcome] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISJ2_TAC THEN
    POP_ASSUM MP_TAC THEN
    SPEC_TAC (`r:(word64 list # l_mem) l_result`, `r:(word64 list # l_mem) l_result`) THEN
    MATCH_MP_TAC l_result_INDUCT THEN CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[l_program_outcome_rel; l_scalar_result; l_map_result;
        l_bind; l_scalar_outcome_rel; FST; SND] THEN ASM_MESON_TAC[];
      GEN_TAC THEN REWRITE_TAC[l_program_outcome_rel; l_scalar_result; l_map_result;
        l_bind; l_scalar_outcome_rel]]]);;

let SCALAR_OUTCOME_FRAME = prove
 (`!mem_rel r d u.
     x64_dmem u = x64_dmem d /\
     x64_regs u RAX = x64_regs d RAX /\
     x64_regs u RDX = x64_regs d RDX /\
     l_scalar_outcome mem_rel r d ==>
     l_scalar_outcome mem_rel r u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[l_scalar_outcome] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN
    POP_ASSUM MP_TAC THEN
    SPEC_TAC (`r:(word64 # l_mem) l_result`, `r:(word64 # l_mem) l_result`) THEN
    MATCH_MP_TAC l_result_INDUCT THEN CONJ_TAC THENL
     [GEN_TAC THEN ASM_REWRITE_TAC[l_scalar_outcome_rel];
      GEN_TAC THEN ASM_REWRITE_TAC[l_scalar_outcome_rel]]]);;

let DRIVER_SUCCESSFUL_RESULT = prove
 (`!nres mem_rel r d.
     l_program_outcome nres mem_rel r d /\ x64_regs d RDX = W64 0 ==>
     ?vs m. r = LOk (vs, m) /\ LENGTH vs = nres /\
            (0 < nres ==> x64_regs d RAX = l_hd0 vs) /\
            mem_rel m (x64_dmem d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[l_program_outcome] THEN STRIP_TAC THENL
   [ASM_MESON_TAC[W64_0_NE_1];
    UNDISCH_TAC `l_program_outcome_rel nres mem_rel r d` THEN
    SPEC_TAC (`r:(word64 list # l_mem) l_result`, `r:(word64 list # l_mem) l_result`) THEN
    MATCH_MP_TAC l_result_INDUCT THEN CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[l_program_outcome_rel] THEN STRIP_TAC THEN
      EXISTS_TAC `FST (a:word64 list # l_mem)` THEN EXISTS_TAC `SND (a:word64 list # l_mem)` THEN
      ASM_REWRITE_TAC[PAIR];
      GEN_TAC THEN REWRITE_TAC[l_program_outcome_rel] THEN ASM_MESON_TAC[W64_0_NE_2]]]);;

let DRIVER_SUCCESSFUL_WORD = prove
 (`!nres mem_rel r d.
     0 < nres /\ l_program_outcome nres mem_rel r d /\ x64_regs d RDX = W64 0 ==>
     ?vs m. r = LOk (vs, m) /\ x64_regs d RAX = l_hd0 vs /\ mem_rel m (x64_dmem d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`nres:num`; `mem_rel:l_mem->(word64->(byte8)option)->bool`;
                 `r:(word64 list # l_mem) l_result`; `d:x64_data`] DRIVER_SUCCESSFUL_RESULT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `vs:word64 list` (X_CHOOSE_THEN `m:l_mem` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `vs:word64 list` THEN EXISTS_TAC `m:l_mem` THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: Two-phase driver dispatch & error observation                     *)
(* (`AguaLDriverErrorObservation.v`)                                         *)
(* ------------------------------------------------------------------------- *)
let HALF_MODULUS = new_definition `HALF_MODULUS = 2 EXP 63`;;

let l_driver_result = new_recursive_definition l_result_RECURSION
 `(!(vm:word64 list # l_mem) second.
     l_driver_result (LOk vm) second =
       if U64 (l_hd0 (FST vm)) < HALF_MODULUS then LOk vm
       else second (w64_sub (l_hd0 (FST vm)) (W64 HALF_MODULUS)) (SND vm)) /\
  (!e second.
     l_driver_result (LError e) second = LError e)`;;

let l_driver_source_error = new_definition
 `l_driver_source_error first second e <=>
    first = LError e \/
    ?vs (m:l_mem). first = LOk (vs, m) /\
           HALF_MODULUS <= U64 (l_hd0 vs) /\
           second (w64_sub (l_hd0 vs) (W64 HALF_MODULUS)) m = LError e`;;

let DRIVER_SOURCE_ERROR_RESULT = prove
 (`!first second e.
     l_driver_source_error first second e <=>
     l_driver_result first second = LError e`,
  MATCH_MP_TAC l_result_INDUCT THEN CONJ_TAC THENL
   [GEN_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[l_driver_source_error; l_driver_result; distinctness "l_result";
      injectivity "l_result"] THEN
    COND_CASES_TAC THENL
     [REWRITE_TAC[distinctness "l_result"] THEN
      STRIP_TAC THEN SUBGOAL_THEN `FST (a:word64 list # l_mem) = vs` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[PAIR_EQ; PAIR]; ALL_TAC] THEN
      ASM_MESON_TAC[NOT_LE];
      EQ_TAC THENL
       [STRIP_TAC THEN
        SUBGOAL_THEN `FST (a:word64 list # l_mem) = vs /\ SND (a:word64 list # l_mem) = m`
          STRIP_ASSUME_TAC THENL
         [ASM_MESON_TAC[PAIR_EQ; PAIR]; ASM_REWRITE_TAC[]];
        DISCH_TAC THEN EXISTS_TAC `FST (a:word64 list # l_mem)` THEN
        EXISTS_TAC `SND (a:word64 list # l_mem)` THEN
        ASM_REWRITE_TAC[PAIR; GSYM NOT_LT]]];
    GEN_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[l_driver_source_error; l_driver_result; distinctness "l_result";
      injectivity "l_result"]]);;

let l_source_reply = new_definition
 `l_source_reply r d <=>
    x64_regs d RDX = W64 1 \/
    (x64_regs d RDX = W64 0 /\
      ?vs (m:l_mem). r = LOk (vs, m) /\ x64_regs d RAX = l_hd0 vs) \/
    (x64_regs d RDX = W64 2 /\
      ?e. r = LError e /\ ~(e = LErr_OutOfFuel) /\ x64_regs d RAX = l_error_code e)`;;

let SOURCE_REPLY_ERROR = prove
 (`!r d code.
     l_source_reply r d ==>
     ((x64_regs d RDX = W64 2 /\ x64_regs d RAX = code) <=>
      (~(x64_regs d RDX = W64 1) /\
       ?e. r = LError e /\ ~(e = LErr_OutOfFuel) /\ l_error_code e = code))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[l_source_reply] THEN DISCH_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM W64_1_NE_2];
      FIRST_X_ASSUM DISJ_CASES_TAC THENL
       [ASM_MESON_TAC[W64_1_NE_2];
        FIRST_X_ASSUM DISJ_CASES_TAC THENL
         [ASM_MESON_TAC[W64_0_NE_2];
          ASM_MESON_TAC[]]]];
    STRIP_TAC THEN FIRST_X_ASSUM DISJ_CASES_TAC THENL
     [ASM_MESON_TAC[];
      FIRST_X_ASSUM DISJ_CASES_TAC THENL
       [POP_ASSUM (CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `vs:word64 list` (X_CHOOSE_THEN `m:l_mem` (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC))))) THEN
        ASM_REWRITE_TAC[distinctness "l_result"];
        POP_ASSUM (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `e2:l_error` (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
        ASM_REWRITE_TAC[injectivity "l_result"] THEN
        DISCH_THEN (SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[]]]]);;

let CHECKER_ERROR_TAG_ZERO = prove
 (`checker_error_tag (W64 0) = W64 0`,
  REWRITE_TAC[W64_EQ_IFF; CHECKER_ERROR_TAG_UNSIGNED; U64_W64; WORD64_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let NONZERO_TAG_ABORT = prove
 (`!e code.
     l_error_code e = code /\ ~(checker_error_tag code = W64 0) ==>
     e = LErr_Aborted code`,
  MATCH_MP_TAC l_error_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[l_error_code; CHECKER_ERROR_TAG_ZERO]);;

let SOURCE_REPLY_ABORT_WITNESS = prove
 (`!first second d.
     l_source_reply (l_driver_result first second) d /\
     x64_regs d RDX = W64 2 /\
     ~(checker_error_tag (x64_regs d RAX) = W64 0) ==>
     l_driver_result first second = LError (LErr_Aborted (x64_regs d RAX)) /\
     l_driver_source_error first second (LErr_Aborted (x64_regs d RAX))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`l_driver_result first second`; `d:x64_data`; `x64_regs d RAX`] SOURCE_REPLY_ERROR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `e = LErr_Aborted (x64_regs d RAX)` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC NONZERO_TAG_ABORT THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[DRIVER_SOURCE_ERROR_RESULT]]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: Abort reason table consistency & exit-code classification         *)
(* (`AguaLAbortClass.v` + `AguaLDriverAbortClass.v` + `X64_elf_call`)        *)
(* ------------------------------------------------------------------------- *)
let l_class_bits = new_definition `l_class_bits code = eval_l_bin BAnd code (W64 3)`;;
let l_reason_idx = new_definition `l_reason_idx code = U64 (eval_l_bin BShr code (W64 2))`;;

let l_opt_tag_eq = new_recursive_definition option_RECURSION
 `(!tag. l_opt_tag_eq tag NONE <=> F) /\
  (!tag t. l_opt_tag_eq tag (SOME t) <=> tag = W64 t)`;;

let l_abort_consistent = new_definition
 `l_abort_consistent reason_tags code <=>
    let tag = l_class_bits code in
    (tag = W64 0 \/ tag = W64 1 \/ tag = W64 2) /\
    l_opt_tag_eq tag (l_get_n reason_tags (l_reason_idx code))`;;

let l_abort_listed = new_definition
 `l_abort_listed reason_tags code <=>
    (l_class_bits code = W64 0 \/ l_class_bits code = W64 1 \/ l_class_bits code = W64 2) /\
    ?t. l_get_n reason_tags (l_reason_idx code) = SOME t /\ l_class_bits code = W64 t`;;

let l_allowed_err = new_recursive_definition l_error_RECURSION
 `(!p. l_allowed_err p LErr_OutOfFuel <=> T) /\
  (!p. l_allowed_err p LErr_OutOfBounds <=> T) /\
  (!p f. l_allowed_err p (LErr_NoFunction f) <=> T) /\
  (!p c. l_allowed_err p (LErr_Aborted c) <=> p c)`;;

let l_allowed = new_recursive_definition l_result_RECURSION
 `(!p v. l_allowed p (LOk v) <=> T) /\
  (!p e. l_allowed p (LError e) <=> l_allowed_err p e)`;;

let l_error_report = new_definition
 `l_error_report reason_tags r code <=>
    l_abort_listed reason_tags code /\
    (~(checker_error_tag code = W64 0) ==>
      (checker_error_tag code = W64 1 \/ checker_error_tag code = W64 2) /\
      r = LError (LErr_Aborted code))`;;

let L_CLASS_BITS_EQ_TAG = prove
 (`!code. l_class_bits code = checker_error_tag code`,
  REWRITE_TAC[l_class_bits; checker_error_tag]);;

let L_ABORT_LISTED_OF_CONSISTENT = prove
 (`!reason_tags code.
     l_abort_consistent reason_tags code ==> l_abort_listed reason_tags code`,
  REPEAT GEN_TAC THEN REWRITE_TAC[l_abort_consistent; l_abort_listed] THEN
  CONV_TAC (ONCE_DEPTH_CONV let_CONV) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  STRUCT_CASES_TAC (ISPEC `l_get_n (reason_tags:num list) (l_reason_idx code)` (cases "option")) THEN
  REWRITE_TAC[l_opt_tag_eq] THEN DISCH_TAC THEN EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[]);;

let L_DRIVER_DISPATCH_SAFE = prove
 (`!p first second.
     l_allowed p first /\ (!n m. l_allowed p (second n m)) ==>
     l_allowed p (l_driver_result first second)`,
  GEN_TAC THEN MATCH_MP_TAC l_result_INDUCT THEN CONJ_TAC THENL
   [GEN_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC[l_driver_result] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[l_allowed];
    GEN_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[l_driver_result]]);;

let L_ABORT_FAILURE_LISTED = prove
 (`!reason_tags r e.
     l_abort_consistent reason_tags (W64 0) /\
     l_allowed (l_abort_consistent reason_tags) r /\
     r = LError e ==>
     l_abort_listed reason_tags (l_error_code e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC L_ABORT_LISTED_OF_CONSISTENT THEN
  POP_ASSUM SUBST_ALL_TAC THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[l_allowed] THEN
  SPEC_TAC (`e:l_error`, `e:l_error`) THEN
  MATCH_MP_TAC l_error_INDUCT THEN
  REWRITE_TAC[l_allowed_err; l_error_code]);;

let L_DRIVER_ERROR_EXIT_CLASS = prove
 (`!reason_tags first second d.
     l_abort_consistent reason_tags (W64 0) /\
     l_allowed (l_abort_consistent reason_tags) first /\
     (!n m. l_allowed (l_abort_consistent reason_tags) (second n m)) /\
     l_source_reply (l_driver_result first second) d /\
     x64_regs d RDX = W64 2 ==>
     l_error_report reason_tags (l_driver_result first second) (x64_regs d RAX) /\
     (~(checker_error_tag (x64_regs d RAX) = W64 0) ==>
       (checker_exit_code d = 1 \/ checker_exit_code d = 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ISPECL [`l_driver_result first second`; `d:x64_data`; `x64_regs d RAX`] SOURCE_REPLY_ERROR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `l_abort_listed reason_tags (x64_regs d RAX)` ASSUME_TAC THENL
   [SUBGOAL_THEN `x64_regs d RAX = l_error_code e` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC (ISPECL [`reason_tags:num list`; `l_driver_result first second`; `e:l_error`] L_ABORT_FAILURE_LISTED) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      CONJ_TAC THENL
       [MATCH_MP_TAC L_DRIVER_DISPATCH_SAFE THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC]]; ALL_TAC] THEN
  SUBGOAL_THEN `checker_error_tag (x64_regs d RAX) = W64 0 \/
                checker_error_tag (x64_regs d RAX) = W64 1 \/
                checker_error_tag (x64_regs d RAX) = W64 2` ASSUME_TAC THENL
   [MP_TAC (REWRITE_RULE[l_abort_listed; L_CLASS_BITS_EQ_TAG]
      (ASSUME `l_abort_listed reason_tags (x64_regs d RAX)`)) THEN
    DISCH_THEN (ACCEPT_TAC o CONJUNCT1); ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[l_error_report] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
     [POP_ASSUM MP_TAC THEN POP_ASSUM DISJ_CASES_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      SUBGOAL_THEN `e = LErr_Aborted (x64_regs d RAX)` SUBST_ALL_TAC THENL
       [MATCH_MP_TAC NONZERO_TAG_ABORT THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]]];
    DISCH_TAC THEN
    MP_TAC (SPEC `d:x64_data` EXIT_ABORT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `checker_error_tag (x64_regs d RAX) = W64 0 \/
                 checker_error_tag (x64_regs d RAX) = W64 1 \/
                 checker_error_tag (x64_regs d RAX) = W64 2` THEN
    DISCH_THEN (DISJ_CASES_THEN2 (fun h -> ASM_REWRITE_TAC[h] THEN UNDISCH_TAC `~(checker_error_tag (x64_regs d RAX) = W64 0)` THEN REWRITE_TAC[h])
      (DISJ_CASES_THEN (fun h -> REWRITE_TAC[h; ABORT_STATUS_ONE; ABORT_STATUS_TWO])))]);;

(* Exact 160-entry pinned reason table from upstream ConAgua scripts/reasons.tsv *)
(* (SHA256 a11bc136461c92d377e4f42fa918ed4376731742ba759826a9bd4f5509c45090).   *)
let pinned_reason_tags = new_definition
 `pinned_reason_tags =
   [0; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2;
    2; 2; 2; 2; 2; 2; 2; 2; 2; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1;
    1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1;
    1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1;
    1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0;
    1; 1; 1; 1; 1; 2; 2; 2; 2; 2]`;;

let PINNED_REASON_TAGS_LENGTH = prove
 (`LENGTH pinned_reason_tags = 160`,
  REWRITE_TAC[pinned_reason_tags; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let PINNED_REASON_ZERO_CONSISTENT = prove
 (`l_abort_consistent pinned_reason_tags (W64 0)`,
  REWRITE_TAC[l_abort_consistent] THEN CONV_TAC (ONCE_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[L_CLASS_BITS_EQ_TAG; CHECKER_ERROR_TAG_ZERO] THEN
  SUBGOAL_THEN `l_reason_idx (W64 0) = 0` SUBST1_TAC THENL
   [REWRITE_TAC[l_reason_idx; eval_l_bin; w64_shr; U64_W64; WORD64_MOD] THEN
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[pinned_reason_tags; l_get_n; l_opt_tag_eq]]);;

let agua_driver_outcome_theorems = [
  "L_PLAIN_BOUNDS", L_PLAIN_BOUNDS;
  "L_PLAIN_MISSING", L_PLAIN_MISSING;
  "L_PLAIN_ABORT", L_PLAIN_ABORT;
  "PROGRAM_SCALAR_OUTCOME", PROGRAM_SCALAR_OUTCOME;
  "SCALAR_OUTCOME_FRAME", SCALAR_OUTCOME_FRAME;
  "DRIVER_SUCCESSFUL_RESULT", DRIVER_SUCCESSFUL_RESULT;
  "DRIVER_SUCCESSFUL_WORD", DRIVER_SUCCESSFUL_WORD;
  "DRIVER_SOURCE_ERROR_RESULT", DRIVER_SOURCE_ERROR_RESULT;
  "SOURCE_REPLY_ERROR", SOURCE_REPLY_ERROR;
  "CHECKER_ERROR_TAG_ZERO", CHECKER_ERROR_TAG_ZERO;
  "NONZERO_TAG_ABORT", NONZERO_TAG_ABORT;
  "SOURCE_REPLY_ABORT_WITNESS", SOURCE_REPLY_ABORT_WITNESS;
  "L_CLASS_BITS_EQ_TAG", L_CLASS_BITS_EQ_TAG;
  "L_ABORT_LISTED_OF_CONSISTENT", L_ABORT_LISTED_OF_CONSISTENT;
  "L_DRIVER_DISPATCH_SAFE", L_DRIVER_DISPATCH_SAFE;
  "L_ABORT_FAILURE_LISTED", L_ABORT_FAILURE_LISTED;
  "L_DRIVER_ERROR_EXIT_CLASS", L_DRIVER_ERROR_EXIT_CLASS;
  "PINNED_REASON_TAGS_LENGTH", PINNED_REASON_TAGS_LENGTH;
  "PINNED_REASON_ZERO_CONSISTENT", PINNED_REASON_ZERO_CONSISTENT;
];;

let () =
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Nonclosed ConAgua driver outcome theorem: " ^ name);
    Printf.printf "[AGUA DRIVER OUTCOME VERIFIED] %s\n%!" name
  ) agua_driver_outcome_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in agua_driver_outcome";;
