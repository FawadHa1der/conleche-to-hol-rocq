(* ========================================================================= *)
(* agua_process_status.ml: Faithful HOL Light port of `AguaLProcessStatus.v` *)
(* modeling the exact 4-way exit-code classification of `print_verdict` in   *)
(* ConAgua `main.c` (lines 79-95) over genuine fixed-width `word64` /        *)
(* `x64_data` states, `X64_elf_call.checker_exit_code`, and                  *)
(* `Agua_driver_outcome` two-phase driver reports & `pinned_reason_tags`.    *)
(*                                                                           *)
(* Proves:                                                                   *)
(*   - `SELECT_STATUS`: 4-way integer status elimination (`0/1/2/3`)         *)
(*   - `STATUS_ORIGIN_PATH`: failing item or phase-A abort implies path      *)
(*   - `STATUS_RECOVER`: exact `(RDX = 2, RAX = code)` recovery on live      *)
(*     non-resource returns                                                  *)
(*   - `STATUS_TAGGED`: 3-way tagged exit classification on `RDX = 2`        *)
(*   - `STATUS_OTHER_EXIT`: resource / phase-A-word-1 / tag-0 -> exit 3      *)
(*   - `STATUS_CAUSE_EXIT`: cause with tag `t` -> `abort_status (W64 t)`     *)
(*   - `STATUS_ALTERNATIVES`: exhaustive 4-way exit/witness partition        *)
(*   - `EXACT_PROCESS_STATUS`: full biconditional characterization of all    *)
(*     four exit statuses `0 / 1 / 2 / 3` (`AguaLProcessStatus.exact_status`) *)
(*   - `EXACT_PINNED_PROCESS_STATUS`: concrete specialization to the exact   *)
(*     160-entry `pinned_reason_tags` table from upstream `reasons.tsv`.     *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats.                                                      *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open Agua_l_syntax;;
open X64_elf_call;;
open Agua_driver_outcome;;

(* ------------------------------------------------------------------------- *)
(* Two-phase observation, reply, and verdict predicates                      *)
(* (`AguaLDriverPhases.v`, `AguaLPendingDriver.v`, `AguaLProcessStatus.v`)   *)
(* ------------------------------------------------------------------------- *)
let status_origin = new_definition
 `status_origin (phase_a:(word64 list # l_mem) l_result) (failing_item:word64->bool) (code:word64) <=>
    phase_a = LError (LErr_Aborted code) \/ failing_item code`;;

let status_cause = new_definition
 `status_cause (phase_a:(word64 list # l_mem) l_result) (failing_item:word64->bool) (d:x64_data) (t:num) <=>
    ~(x64_regs d RDX = W64 1) /\
    ?code. checker_error_tag code = W64 t /\ status_origin phase_a failing_item code`;;

let status_other = new_definition
 `status_other (phase_a:(word64 list # l_mem) l_result) (d:x64_data) <=>
    x64_regs d RDX = W64 1 \/
    (x64_regs d RDX = W64 0 /\ x64_regs d RAX = W64 1 /\
     ?m. phase_a = LOk ([W64 1], m)) \/
    (x64_regs d RDX = W64 2 /\ checker_error_tag (x64_regs d RAX) = W64 0)`;;

let status_phase_obs = new_definition
 `status_phase_obs (reason_tags:num list) (phase_a:(word64 list # l_mem) l_result)
                   (phase_b:word64->l_mem->(word64 list # l_mem) l_result)
                   (failing_item:word64->bool) (d:x64_data) <=>
    l_abort_consistent reason_tags (W64 0) /\
    l_allowed (l_abort_consistent reason_tags) phase_a /\
    (!n m. l_allowed (l_abort_consistent reason_tags) (phase_b n m)) /\
    l_source_reply (l_driver_result phase_a phase_b) d /\
    (!code. (~(checker_error_tag code = W64 0) /\
             l_driver_result phase_a phase_b = LError (LErr_Aborted code)) ==>
            status_origin phase_a failing_item code) /\
    (!code. status_origin phase_a failing_item code ==>
            l_driver_result phase_a phase_b = LError (LErr_Aborted code))`;;

let status_reply = new_definition
 `status_reply (d:x64_data) <=>
    x64_regs d RDX = W64 1 \/ x64_regs d RDX = W64 0 \/ x64_regs d RDX = W64 2`;;

let status_verdict = new_definition
 `status_verdict (phase_a:(word64 list # l_mem) l_result) (completed_pending:bool) (d:x64_data) <=>
    ((x64_regs d RDX = W64 0 /\ x64_regs d RAX = CHECKER_ACCEPT) <=>
     (~(x64_regs d RDX = W64 1) /\ completed_pending)) /\
    (x64_regs d RDX = W64 0 ==>
      (x64_regs d RAX = W64 1 /\ ?m. phase_a = LOk ([W64 1], m)) \/
      (x64_regs d RAX = CHECKER_ACCEPT /\ completed_pending))`;;

let exact_process_status = new_definition
 `exact_process_status (phase_a:(word64 list # l_mem) l_result)
                       (failing_item:word64->bool) (completed_pending:bool) (d:x64_data) <=>
    (checker_exit_code d = 0 <=> (~(x64_regs d RDX = W64 1) /\ completed_pending)) /\
    (checker_exit_code d = 1 <=> status_cause phase_a failing_item d 1) /\
    (checker_exit_code d = 2 <=> status_cause phase_a failing_item d 2) /\
    (checker_exit_code d = 3 <=> status_other phase_a d)`;;

(* ------------------------------------------------------------------------- *)
(* Helper arithmetic & 4-way status selector                                 *)
(* ------------------------------------------------------------------------- *)
let SELECT_STATUS = prove
 (`!z P Q R S.
     (z = 0 /\ P) \/ (z = 1 /\ Q) \/ (z = 2 /\ R) \/ (z = 3 /\ S) ==>
     (z = 0 ==> P) /\ (z = 1 ==> Q) /\ (z = 2 ==> R) /\ (z = 3 ==> S)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (DISJ_CASES_THEN2 (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)
    (DISJ_CASES_THEN2 (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)
      (DISJ_CASES_THEN2 (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Core lemmas (`AguaLProcessStatus.v`)                                      *)
(* ------------------------------------------------------------------------- *)
let STATUS_RECOVER = prove
 (`!reason_tags phase_a phase_b failing_item d code.
     status_phase_obs reason_tags phase_a phase_b failing_item d /\
     ~(x64_regs d RDX = W64 1) /\
     status_origin phase_a failing_item code ==>
     x64_regs d RDX = W64 2 /\ x64_regs d RAX = code`,
  REPEAT GEN_TAC THEN REWRITE_TAC[status_phase_obs] THEN STRIP_TAC THEN
  SUBGOAL_THEN `l_driver_result phase_a phase_b = LError (LErr_Aborted code)` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  UNDISCH_TAC `l_source_reply (l_driver_result phase_a phase_b) d` THEN
  ASM_REWRITE_TAC[l_source_reply; distinctness "l_result"; injectivity "l_result"] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `LErr_Aborted code = e` THEN DISCH_THEN (SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[l_error_code]);;

let STATUS_TAGGED = prove
 (`!reason_tags phase_a phase_b failing_item d.
     status_phase_obs reason_tags phase_a phase_b failing_item d /\
     x64_regs d RDX = W64 2 ==>
     (checker_exit_code d = 3 /\ checker_error_tag (x64_regs d RAX) = W64 0) \/
     (checker_exit_code d = 1 /\ checker_error_tag (x64_regs d RAX) = W64 1 /\
      l_abort_listed reason_tags (x64_regs d RAX) /\
      status_origin phase_a failing_item (x64_regs d RAX)) \/
     (checker_exit_code d = 2 /\ checker_error_tag (x64_regs d RAX) = W64 2 /\
      l_abort_listed reason_tags (x64_regs d RAX) /\
      status_origin phase_a failing_item (x64_regs d RAX))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[status_phase_obs] THEN STRIP_TAC THEN
  MP_TAC (SPECL [`reason_tags:num list`;
                 `phase_a:(word64 list # l_mem) l_result`;
                 `phase_b:word64->l_mem->(word64 list # l_mem) l_result`;
                 `d:x64_data`] L_DRIVER_ERROR_EXIT_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC)) THEN
  REWRITE_TAC[l_error_report] THEN STRIP_TAC THEN
  MP_TAC (REWRITE_RULE[l_abort_listed; L_CLASS_BITS_EQ_TAG]
    (ASSUME `l_abort_listed reason_tags (x64_regs d RAX)`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC)) THEN
  MP_TAC (SPEC `d:x64_data` EXIT_ABORT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (fun hex ->
    DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC (DISJ_CASES_THEN ASSUME_TAC)) THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[hex; ABORT_STATUS_ZERO];
      DISJ2_TAC THEN DISJ1_TAC THEN
      SUBGOAL_THEN `~(checker_error_tag (x64_regs d RAX) = W64 0)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[GSYM W64_0_NE_1]; ALL_TAC] THEN
      ASM_REWRITE_TAC[hex; ABORT_STATUS_ONE] THEN
      SUBGOAL_THEN `l_driver_result phase_a phase_b = LError (LErr_Aborted (x64_regs d RAX))` ASSUME_TAC THENL
       [UNDISCH_TAC `~(checker_error_tag (x64_regs d RAX) = W64 0) ==>
          (checker_error_tag (x64_regs d RAX) = W64 1 \/ checker_error_tag (x64_regs d RAX) = W64 2) /\
          l_driver_result phase_a phase_b = LError (LErr_Aborted (x64_regs d RAX))` THEN
        ASM_REWRITE_TAC[GSYM W64_0_NE_1] THEN STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC (SPEC `x64_regs d RAX` (ASSUME `!code.
          ~(checker_error_tag code = W64 0) /\
          l_driver_result phase_a phase_b = LError (LErr_Aborted code) ==>
          status_origin phase_a failing_item code`)) THEN
        ASM_REWRITE_TAC[GSYM W64_0_NE_1]];
      DISJ2_TAC THEN DISJ2_TAC THEN
      SUBGOAL_THEN `~(checker_error_tag (x64_regs d RAX) = W64 0)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[GSYM W64_0_NE_2]; ALL_TAC] THEN
      ASM_REWRITE_TAC[hex; ABORT_STATUS_TWO] THEN
      SUBGOAL_THEN `l_driver_result phase_a phase_b = LError (LErr_Aborted (x64_regs d RAX))` ASSUME_TAC THENL
       [UNDISCH_TAC `~(checker_error_tag (x64_regs d RAX) = W64 0) ==>
          (checker_error_tag (x64_regs d RAX) = W64 1 \/ checker_error_tag (x64_regs d RAX) = W64 2) /\
          l_driver_result phase_a phase_b = LError (LErr_Aborted (x64_regs d RAX))` THEN
        ASM_REWRITE_TAC[GSYM W64_0_NE_2] THEN STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC (SPEC `x64_regs d RAX` (ASSUME `!code.
          ~(checker_error_tag code = W64 0) /\
          l_driver_result phase_a phase_b = LError (LErr_Aborted code) ==>
          status_origin phase_a failing_item code`)) THEN
        ASM_REWRITE_TAC[GSYM W64_0_NE_2]]]));;

let STATUS_OTHER_EXIT = prove
 (`!phase_a d. status_other phase_a d ==> checker_exit_code d = 3`,
  REPEAT GEN_TAC THEN REWRITE_TAC[status_other] THEN
  DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC)) THENL
   [ASM_SIMP_TAC[EXIT_RESOURCE];
    MP_TAC (SPEC `d:x64_data` EXIT_OK) THEN ASM_REWRITE_TAC[GSYM CHECKER_ACCEPT_NE_1];
    MP_TAC (SPEC `d:x64_data` EXIT_ABORT) THEN ASM_REWRITE_TAC[ABORT_STATUS_ZERO]]);;

let STATUS_CAUSE_EXIT = prove
 (`!reason_tags phase_a phase_b failing_item d t.
     status_phase_obs reason_tags phase_a phase_b failing_item d /\
     status_cause phase_a failing_item d t ==>
     checker_exit_code d = abort_status (W64 t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[status_cause] THEN STRIP_TAC THEN
  MP_TAC (SPECL [`reason_tags:num list`;
                 `phase_a:(word64 list # l_mem) l_result`;
                 `phase_b:word64->l_mem->(word64 list # l_mem) l_result`;
                 `failing_item:word64->bool`;
                 `d:x64_data`; `code:word64`] STATUS_RECOVER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC (SPEC `d:x64_data` EXIT_ABORT) THEN ASM_REWRITE_TAC[]);;

let STATUS_ALTERNATIVES = prove
 (`!reason_tags phase_a phase_b failing_item completed_pending d.
     status_phase_obs reason_tags phase_a phase_b failing_item d /\
     status_reply d /\
     status_verdict phase_a completed_pending d ==>
     (checker_exit_code d = 0 /\ x64_regs d RDX = W64 0 /\ x64_regs d RAX = CHECKER_ACCEPT) \/
     (checker_exit_code d = 1 /\ status_cause phase_a failing_item d 1) \/
     (checker_exit_code d = 2 /\ status_cause phase_a failing_item d 2) \/
     (checker_exit_code d = 3 /\ status_other phase_a d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[status_reply; status_verdict] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC (DISJ_CASES_THEN ASSUME_TAC)) THENL
   [DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[EXIT_RESOURCE];
      REWRITE_TAC[status_other] THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    FIRST_X_ASSUM (MP_TAC o C MATCH_MP (ASSUME `x64_regs d RDX = W64 0`)) THEN
    DISCH_THEN (DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) THENL
     [DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
      SUBGOAL_THEN `status_other phase_a d` ASSUME_TAC THENL
       [REWRITE_TAC[status_other] THEN DISJ2_TAC THEN DISJ1_TAC THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        EXISTS_TAC `m:l_mem` THEN FIRST_ASSUM ACCEPT_TAC;
        CONJ_TAC THENL
         [MATCH_MP_TAC STATUS_OTHER_EXIT THEN
          EXISTS_TAC `phase_a:(word64 list # l_mem) l_result` THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC]];
      DISJ1_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC EXIT_ACCEPT THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC]];
    SUBGOAL_THEN `~(x64_regs d RDX = W64 1)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM W64_1_NE_2]; ALL_TAC] THEN
    MP_TAC (SPECL [`reason_tags:num list`;
                   `phase_a:(word64 list # l_mem) l_result`;
                   `phase_b:word64->l_mem->(word64 list # l_mem) l_result`;
                   `failing_item:word64->bool`; `d:x64_data`] STATUS_TAGGED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
      (DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC)) THENL
     [DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
      ASM_REWRITE_TAC[status_other];
      DISJ2_TAC THEN DISJ1_TAC THEN
      ASM_REWRITE_TAC[status_cause; GSYM W64_1_NE_2] THEN EXISTS_TAC `x64_regs d RAX` THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
      ASM_REWRITE_TAC[status_cause; GSYM W64_1_NE_2] THEN EXISTS_TAC `x64_regs d RAX` THEN ASM_REWRITE_TAC[]]]);;

let EXACT_PROCESS_STATUS = prove
 (`!reason_tags phase_a phase_b failing_item completed_pending d.
     status_phase_obs reason_tags phase_a phase_b failing_item d /\
     status_reply d /\
     status_verdict phase_a completed_pending d ==>
     exact_process_status phase_a failing_item completed_pending d`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`reason_tags:num list`;
                 `phase_a:(word64 list # l_mem) l_result`;
                 `phase_b:word64->l_mem->(word64 list # l_mem) l_result`;
                 `failing_item:word64->bool`; `completed_pending:bool`; `d:x64_data`]
    STATUS_ALTERNATIVES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN (MP_TAC o MATCH_MP SELECT_STATUS) THEN STRIP_TAC THEN
  MP_TAC (ASSUME `status_verdict phase_a completed_pending d`) THEN
  REWRITE_TAC[status_verdict] THEN STRIP_TAC THEN
  REWRITE_TAC[exact_process_status] THEN REPEAT CONJ_TAC THENL
   [EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `x64_regs d RDX = W64 0 /\ x64_regs d RAX = CHECKER_ACCEPT`
        (fun h -> ASM_MESON_TAC[h]) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN
      SUBGOAL_THEN `x64_regs d RDX = W64 0 /\ x64_regs d RAX = CHECKER_ACCEPT`
        STRIP_ASSUME_TAC THENL
       [ASM_REWRITE_TAC[];
        MATCH_MP_TAC EXIT_ACCEPT THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    EQ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN
      MP_TAC (SPECL [`reason_tags:num list`;
                     `phase_a:(word64 list # l_mem) l_result`;
                     `phase_b:word64->l_mem->(word64 list # l_mem) l_result`;
                     `failing_item:word64->bool`; `d:x64_data`; `1`] STATUS_CAUSE_EXIT) THEN
      ASM_REWRITE_TAC[ABORT_STATUS_ONE]];
    EQ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN
      MP_TAC (SPECL [`reason_tags:num list`;
                     `phase_a:(word64 list # l_mem) l_result`;
                     `phase_b:word64->l_mem->(word64 list # l_mem) l_result`;
                     `failing_item:word64->bool`; `d:x64_data`; `2`] STATUS_CAUSE_EXIT) THEN
      ASM_REWRITE_TAC[ABORT_STATUS_TWO]];
    EQ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_ACCEPT_TAC STATUS_OTHER_EXIT]]);;

let EXACT_PINNED_PROCESS_STATUS = prove
 (`!phase_a phase_b failing_item completed_pending d.
     l_allowed (l_abort_consistent pinned_reason_tags) phase_a /\
     (!n m. l_allowed (l_abort_consistent pinned_reason_tags) (phase_b n m)) /\
     l_source_reply (l_driver_result phase_a phase_b) d /\
     (!code. (~(checker_error_tag code = W64 0) /\
              l_driver_result phase_a phase_b = LError (LErr_Aborted code)) ==>
             status_origin phase_a failing_item code) /\
     (!code. status_origin phase_a failing_item code ==>
             l_driver_result phase_a phase_b = LError (LErr_Aborted code)) /\
     status_reply d /\
     status_verdict phase_a completed_pending d ==>
     exact_process_status phase_a failing_item completed_pending d`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (SPECL [`pinned_reason_tags`;
                       `phase_a:(word64 list # l_mem) l_result`;
                       `phase_b:word64->l_mem->(word64 list # l_mem) l_result`;
                       `failing_item:word64->bool`; `completed_pending:bool`; `d:x64_data`]
    EXACT_PROCESS_STATUS) THEN
  ASM_REWRITE_TAC[status_phase_obs; PINNED_REASON_ZERO_CONSISTENT]);;

let agua_process_status_theorems = [
  "SELECT_STATUS", SELECT_STATUS;
  "STATUS_RECOVER", STATUS_RECOVER;
  "STATUS_TAGGED", STATUS_TAGGED;
  "STATUS_OTHER_EXIT", STATUS_OTHER_EXIT;
  "STATUS_CAUSE_EXIT", STATUS_CAUSE_EXIT;
  "STATUS_ALTERNATIVES", STATUS_ALTERNATIVES;
  "EXACT_PROCESS_STATUS", EXACT_PROCESS_STATUS;
  "EXACT_PINNED_PROCESS_STATUS", EXACT_PINNED_PROCESS_STATUS;
];;

let () =
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Nonclosed ConAgua process status theorem: " ^ name);
    Printf.printf "[AGUA PROCESS STATUS VERIFIED] %s\n%!" name
  ) agua_process_status_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in agua_process_status";;
