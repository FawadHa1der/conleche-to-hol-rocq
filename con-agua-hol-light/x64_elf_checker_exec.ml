(* ========================================================================= *)
(* x64_elf_checker_exec.ml: Faithful HOL Light port of `X64TextRebase.v`     *)
(* (row-level PIE relocation), `X64ELFChecker.v`, and `X64AbiOverlay.v`      *)
(* end-to-end lifting — connecting `x64_elf_mapping.ml`, `x64_elf_sparse.ml`,*)
(* `x64_code_overlay.ml`, `x64_sized_host.ml`, and `x64_decode_checker.ml`   *)
(* into the complete ELF64-file-to-concrete-x64-numeric-execution chain.     *)
(*                                                                           *)
(* Proves (12 zero-MESON theorems):                                          *)
(*   - Part 1 (`X64TextRebase.v`): PIE load-bias relocation of sized layouts *)
(*     (`X64_LABEL_OFFSET_LE_TOTAL`, `X64_SIZED_LAYOUT_REBASE`,              *)
(*     `X64_SIZED_LABELS_REBASE`, `X64_DECODED_ROW_REBASE`,                  *)
(*     `X64_DECODED_ROWS_REBASE`).                                           *)
(*   - Part 2 (`X64ELFChecker.v`): exact ELF64 `.text` image loading bridge  *)
(*     (`X64_ELF_BYTES_AT_EQ`, `X64_ELF_INSTALLED_TEXT_LOADED`), full PIE    *)
(*     ELF64-to-label-free numeric execution capstone                        *)
(*     (`X64_ELF_CHECKER_NUMERIC_EXECUTION`), 4-slice ELF64 builder capstone *)
(*     (`X64_ELF_CHECKER_BYTES_NUMERIC_EXECUTION`), sparse ELF64 rebuild     *)
(*     capstone (`X64_ELF_REBUILD_NUMERIC_EXECUTION`), and ABI-apart         *)
(*     physical poststate transfer (`X64_ABI_STATE_OVERLAY_INV`,             *)
(*     `X64_ELF_ABI_NUMERIC_EXECUTION`).                                     *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats, zero MESON.                                          *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open X64_elf_mapping;;
open Agua_checker_abi_result;;
open X64_elf_sparse;;
open X64_code_overlay;;
open X64_loaded_execution;;
open X64_numeric_execution;;
open X64_sized_host;;
open X64_decode_checker;;

(* ------------------------------------------------------------------------- *)
(* Part 1: PIE Load-Bias Relocation of Sized Layouts, Labels & Decoded Rows  *)
(* (`X64TextRebase.v`)                                                       *)
(* ------------------------------------------------------------------------- *)
let X64_LABEL_OFFSET_LE_TOTAL = prove
 (`!xs name z.
     x64_label_offset xs name = SOME z ==> z <= x64_total_bytes xs`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[x64_label_offset; distinctness "option"];
    REPEAT GEN_TAC THEN
    MP_TAC (ISPEC `h:x64_dir#num` PAIR_SURJECTIVE) THEN
    DISCH_THEN (X_CHOOSE_THEN `d:x64_dir` (X_CHOOSE_THEN `w:num` SUBST1_TAC)) THEN
    REWRITE_TAC[x64_label_offset; x64_total_bytes; FST; SND] THEN
    SPEC_TAC (`d:x64_dir`, `d:x64_dir`) THEN MATCH_MP_TAC x64_dir_INDUCT THEN
    CONJ_TAC THEN GEN_TAC THEN REWRITE_TAC[] THENL
     [COND_CASES_TAC THEN REWRITE_TAC[] THENL
       [REWRITE_TAC[injectivity "option"] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
        REWRITE_TAC[LE_0];
        DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `u:num` ASSUME_TAC)
          (ISPEC `x64_label_offset t name` (cases "option")) THEN
        ASM_REWRITE_TAC[distinctness "option"; injectivity "option"] THEN
        DISCH_THEN (SUBST1_TAC o SYM) THEN REWRITE_TAC[LE_ADD_LCANCEL] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `name:num list` THEN
        FIRST_ASSUM ACCEPT_TAC];
      DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `u:num` ASSUME_TAC)
        (ISPEC `x64_label_offset t name` (cases "option")) THEN
      ASM_REWRITE_TAC[distinctness "option"; injectivity "option"] THEN
      DISCH_THEN (SUBST1_TAC o SYM) THEN REWRITE_TAC[LE_ADD_LCANCEL] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `name:num list` THEN
      FIRST_ASSUM ACCEPT_TAC]]);;

let x64_closed_targets = new_definition
 `x64_closed_targets (xs:(x64_dir#num) list) <=>
    !k op n.
      k < LENGTH xs /\ EL k xs = (XDirInstr op, n) /\ x64_transfer op ==>
      ?z. x64_label_offset xs (x64_target_name op) = SOME z`;;

let X64_SIZED_LAYOUT_REBASE = prove
 (`!start bias xs.
     x64_sized_layout start xs /\ (start + bias) + x64_total_bytes xs < WORD64_MOD ==>
     x64_sized_layout (start + bias) xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_sized_layout] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_SIZED_LABELS_REBASE = prove
 (`!start bias xs name z.
     x64_sized_layout start xs /\
     x64_label_offset xs name = SOME z ==>
     x64_sized_labels (start + bias) xs name =
       W64 (U64 (x64_sized_labels start xs name) + bias)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_sized_layout; x64_sized_labels] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[U64_W64] THEN
  SUBGOAL_THEN `start + z < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `start + x64_total_bytes xs` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[LE_ADD_LCANCEL] THEN MATCH_MP_TAC X64_LABEL_OFFSET_LE_TOTAL THEN
      EXISTS_TAC `name:num list` THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    SUBGOAL_THEN `(start + z) MOD WORD64_MOD = start + z` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC;
      AP_TERM_TAC THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN
      MATCH_ACCEPT_TAC ADD_SYM]]);;

let X64_DECODED_ROW_REBASE = prove
 (`!start bias text xs p op n.
     x64_sized_layout start xs /\
     (start + bias) + LENGTH text < WORD64_MOD /\
     (x64_transfer op ==> ?z. x64_label_offset xs (x64_target_name op) = SOME z) /\
     x64_decoded_row x64_decode_at (x64_sized_labels start xs)
       (x64_text_image start text) (W64 p) op n ==>
     x64_decoded_row x64_decode_at (x64_sized_labels (start + bias) xs)
       (x64_text_image (start + bias) text) (W64 (p + bias)) op n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_decoded_row] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `bs:byte8 list` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `bs:byte8 list` THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_TEXT_REBASE THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    GEN_TAC THEN MATCH_MP_TAC X64_DECODE_REBASE THEN
    EXISTS_TAC `x64_sized_labels start xs` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_ACCEPT_TAC;
      DISCH_TAC THEN
      FIRST_X_ASSUM (MP_TAC o C MATCH_MP (ASSUME `x64_transfer op`)) THEN
      DISCH_THEN (X_CHOOSE_THEN `z:num` ASSUME_TAC) THEN
      MATCH_MP_TAC X64_SIZED_LABELS_REBASE THEN
      EXISTS_TAC `z:num` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

let X64_DECODED_ROWS_REBASE = prove
 (`!start bias text xs.
     x64_sized_layout start xs /\
     (start + bias) + LENGTH text < WORD64_MOD /\
     x64_closed_targets xs /\
     x64_decoded_rows x64_decode_at (x64_sized_labels start xs)
       (x64_text_image start text) start xs ==>
     x64_decoded_rows x64_decode_at (x64_sized_labels (start + bias) xs)
       (x64_text_image (start + bias) text) (start + bias) xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_decoded_rows; x64_closed_targets] THEN
  STRIP_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[x64_sized_pc] THEN
  SUBGOAL_THEN `(start + bias) + x64_size_before xs k = (start + x64_size_before xs k) + bias`
    SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC ADD_SYM;
    MATCH_MP_TAC X64_DECODED_ROW_REBASE THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`k:num`; `n:num`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      SUBGOAL_THEN `W64 (start + x64_size_before xs k) = x64_sized_pc start xs k` SUBST1_TAC THENL
       [REWRITE_TAC[x64_sized_pc];
        FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: ELF64 Text Loading & End-to-End ELF64 Numeric Execution Capstones *)
(* (`X64ELFChecker.v`, `X64ELFSparse.v`, `X64AbiOverlay.v`)                  *)
(* ------------------------------------------------------------------------- *)
let X64_ELF_BYTES_AT_EQ = prove
 (`!m p xs. elf_bytes_at m p xs <=> x64_bytes_at m p xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[elf_bytes_at; X64_BYTES_AT_INDEX] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC ELF_NTH_EL THEN FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `elf_nth (xs:byte8 list) i = SOME x` THEN
    REWRITE_TAC[ELF_NTH_SOME_IFF] THEN STRIP_TAC THEN
    POP_ASSUM (SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_ELF_INSTALLED_TEXT_LOADED = prove
 (`!f text bias slots value old.
     elf_extent f = 2711704 /\
     elf_file_at f 1496380 text /\
     LENGTH text = 1132694 /\
     2642696 + bias < WORD64_MOD /\
     (!slot. MEM slot slots ==> slot + 8 <= 1500476 \/ 2633170 <= slot) ==>
     x64_loaded_image (x64_text_image (1500476 + bias) text)
                      (elf_install_image f bias slots value old)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_TEXT_LOADED THEN
  REWRITE_TAC[GSYM X64_ELF_BYTES_AT_EQ] THEN
  MATCH_MP_TAC ELF_INSTALLED_TEXT THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* Capstone 1: Full PIE-rebased ELF64 file -> concrete x64 byte decoder ->
   label-free physical numeric execution with constructive poststate non-vacuity *)
let X64_ELF_CHECKER_NUMERIC_EXECUTION = prove
 (`!f text bias slots value old xs P Q d p.
     elf_extent f = 2711704 /\
     elf_file_at f 1496380 text /\
     LENGTH text = 1132694 /\
     2642696 + bias < WORD64_MOD /\
     (!slot. MEM slot slots ==> slot + 8 <= 1500476 \/ 2633170 <= slot) /\
     x64_sized_layout 1500476 xs /\
     x64_total_bytes xs <= 1132694 /\
     x64_closed_targets xs /\
     x64_decoded_rows x64_decode_at (x64_sized_labels 1500476 xs)
       (x64_text_image 1500476 text) 1500476 xs /\
     x64_dmem d = elf_install_image f bias slots value old /\
     (!x y. P x /\ x64_state_overlay (x64_text_image (1500476 + bias) text) x y ==> Q y) /\
     x64_ev (x64_sized_exec (1500476 + bias) xs) P
       (MK_x64_state (x64_hidden (x64_text_image (1500476 + bias) text) d) p) ==>
     x64_terminates (x64_numeric_step x64_numeric_decode x64_numeric_target) Q
       (MK_x64_state d p) /\ (?t. Q t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(1500476 + bias) + LENGTH (text:byte8 list) < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2642696 + bias` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(1500476 + bias) + 1132694 = (1500476 + 1132694) + bias` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC ADD_SYM;
      REWRITE_TAC[LT_ADD_RCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(1500476 + bias) + x64_total_bytes xs < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `(1500476 + bias) + LENGTH (text:byte8 list)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[LE_ADD_LCANCEL]; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_CONCRETE_CHECKER_NUMERIC_EXECUTION THEN
  MAP_EVERY EXISTS_TAC
    [`1500476 + bias`; `xs:(x64_dir#num) list`;
     `x64_text_image (1500476 + bias) text`; `P:x64_state->bool`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC X64_SIZED_LAYOUT_REBASE THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_DECODED_ROWS_REBASE THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC X64_ELF_INSTALLED_TEXT_LOADED THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* Capstone 2: Concrete 4-slice ELF64 file builder (`elf_checker_file_bytes`)
   -> concrete label-free numeric x86-64 execution *)
let X64_ELF_CHECKER_BYTES_NUMERIC_EXECUTION = prove
 (`!hdr relas dyn text other bias slots value old xs P Q d p.
     LENGTH hdr = 680 /\ LENGTH relas = 840 /\ LENGTH dyn = 416 /\ LENGTH text = 1132694 /\
     2642696 + bias < WORD64_MOD /\
     (!slot. MEM slot slots ==> slot + 8 <= 1500476 \/ 2633170 <= slot) /\
     x64_sized_layout 1500476 xs /\
     x64_total_bytes xs <= 1132694 /\
     x64_closed_targets xs /\
     x64_decoded_rows x64_decode_at (x64_sized_labels 1500476 xs)
       (x64_text_image 1500476 text) 1500476 xs /\
     x64_dmem d =
       elf_install_image (elf_checker_file_bytes hdr relas dyn text other) bias slots value old /\
     (!x y. P x /\ x64_state_overlay (x64_text_image (1500476 + bias) text) x y ==> Q y) /\
     x64_ev (x64_sized_exec (1500476 + bias) xs) P
       (MK_x64_state (x64_hidden (x64_text_image (1500476 + bias) text) d) p) ==>
     x64_terminates (x64_numeric_step x64_numeric_decode x64_numeric_target) Q
       (MK_x64_state d p) /\ (?t. Q t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`hdr:byte8 list`; `relas:byte8 list`; `dyn:byte8 list`;
                 `text:byte8 list`; `other:num->byte8`] ELF_CHECKER_SLICES) THEN
  ASM_REWRITE_TAC[elf_checker_file] THEN STRIP_TAC THEN
  MATCH_MP_TAC X64_ELF_CHECKER_NUMERIC_EXECUTION THEN
  MAP_EVERY EXISTS_TAC
    [`elf_checker_file_bytes hdr relas dyn text other`; `text:byte8 list`;
     `bias:num`; `slots:num list`; `value:num->word64`;
     `old:word64->byte8 option`; `xs:(x64_dir#num) list`; `P:x64_state->bool`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* Capstone 3: Sparse ELF64 rebuild (`elf_rebuild`) -> concrete numeric execution *)
let X64_ELF_REBUILD_NUMERIC_EXECUTION = prove
 (`!hdr relas dyn text pieces other bias slots value old xs P Q d p.
     LENGTH hdr = 680 /\ LENGTH relas = 840 /\ LENGTH dyn = 416 /\ LENGTH text = 1132694 /\
     2642696 + bias < WORD64_MOD /\
     (!slot. MEM slot slots ==> slot + 8 <= 1500476 \/ 2633170 <= slot) /\
     x64_sized_layout 1500476 xs /\
     x64_total_bytes xs <= 1132694 /\
     x64_closed_targets xs /\
     x64_decoded_rows x64_decode_at (x64_sized_labels 1500476 xs)
       (x64_text_image 1500476 text) 1500476 xs /\
     x64_dmem d =
       elf_install_image (elf_rebuild hdr relas dyn text pieces other) bias slots value old /\
     (!x y. P x /\ x64_state_overlay (x64_text_image (1500476 + bias) text) x y ==> Q y) /\
     x64_ev (x64_sized_exec (1500476 + bias) xs) P
       (MK_x64_state (x64_hidden (x64_text_image (1500476 + bias) text) d) p) ==>
     x64_terminates (x64_numeric_step x64_numeric_decode x64_numeric_target) Q
       (MK_x64_state d p) /\ (?t. Q t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[elf_rebuild] THEN STRIP_TAC THEN
  MATCH_MP_TAC X64_ELF_CHECKER_BYTES_NUMERIC_EXECUTION THEN
  MAP_EVERY EXISTS_TAC
    [`hdr:byte8 list`; `relas:byte8 list`; `dyn:byte8 list`; `text:byte8 list`;
     `elf_overlay pieces other`; `bias:num`; `slots:num list`; `value:num->word64`;
     `old:word64->byte8 option`; `xs:(x64_dir#num) list`; `P:x64_state->bool`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* Capstone 4: ABI-observable postconditions transfer directly from hidden
   logical state to physical ELF64 poststate whenever .text is apart from ABI *)
let x64_abi_state_pred = new_definition
 `x64_abi_state_pred base size ip ni pp np sp (P:x64_state->bool) <=>
    !s t.
      x64_pc s = x64_pc t /\
      x64_regs (x64_machine s) = x64_regs (x64_machine t) /\
      x64_stat (x64_machine s) = x64_stat (x64_machine t) /\
      (!x. x64_abi_address base size ip ni pp np sp x ==>
           x64_dmem (x64_machine s) (W64 x) = x64_dmem (x64_machine t) (W64 x)) /\
      P s ==> P t`;;

let X64_ABI_STATE_OVERLAY_INV = prove
 (`!image base size ip ni pp np sp P s t.
     x64_abi_image_apart image base size ip ni pp np sp /\
     x64_abi_state_pred base size ip ni pp np sp P /\
     P s /\ x64_state_overlay image s t ==>
     P t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_abi_state_pred; x64_state_overlay; x64_data_overlay] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `s:x64_state` THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_ABI_OVERLAY_PRESERVES THEN
  MAP_EVERY EXISTS_TAC
    [`image:word64->byte8 option`; `base:num`; `size:num`;
     `ip:num`; `ni:num`; `pp:num`; `np:num`; `sp:num`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[x64_data_overlay] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_ELF_ABI_NUMERIC_EXECUTION = prove
 (`!f text bias slots value old xs base size ip ni pp np sp P d p.
     elf_extent f = 2711704 /\
     elf_file_at f 1496380 text /\
     LENGTH text = 1132694 /\
     2642696 + bias < WORD64_MOD /\
     (!slot. MEM slot slots ==> slot + 8 <= 1500476 \/ 2633170 <= slot) /\
     x64_text_apart (1500476 + bias) 1132694 base size ip ni pp np sp /\
     x64_abi_state_pred base size ip ni pp np sp P /\
     x64_sized_layout 1500476 xs /\
     x64_total_bytes xs <= 1132694 /\
     x64_closed_targets xs /\
     x64_decoded_rows x64_decode_at (x64_sized_labels 1500476 xs)
       (x64_text_image 1500476 text) 1500476 xs /\
     x64_dmem d = elf_install_image f bias slots value old /\
     x64_ev (x64_sized_exec (1500476 + bias) xs) P
       (MK_x64_state (x64_hidden (x64_text_image (1500476 + bias) text) d) p) ==>
     x64_terminates (x64_numeric_step x64_numeric_decode x64_numeric_target) P
       (MK_x64_state d p) /\ (?t. P t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC X64_ELF_CHECKER_NUMERIC_EXECUTION THEN
  MAP_EVERY EXISTS_TAC
    [`f:elf_file`; `text:byte8 list`; `bias:num`; `slots:num list`;
     `value:num->word64`; `old:word64->byte8 option`;
     `xs:(x64_dir#num) list`; `P:x64_state->bool`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_ABI_STATE_OVERLAY_INV THEN
  MAP_EVERY EXISTS_TAC
    [`x64_text_image (1500476 + bias) text`;
     `base:num`; `size:num`; `ip:num`; `ni:num`; `pp:num`; `np:num`; `sp:num`;
     `x:x64_state`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC X64_TEXT_APART_IMP_ABI_APART THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_elf_checker_exec_theorems =
 [ "X64_LABEL_OFFSET_LE_TOTAL", X64_LABEL_OFFSET_LE_TOTAL;
   "X64_SIZED_LAYOUT_REBASE", X64_SIZED_LAYOUT_REBASE;
   "X64_SIZED_LABELS_REBASE", X64_SIZED_LABELS_REBASE;
   "X64_DECODED_ROW_REBASE", X64_DECODED_ROW_REBASE;
   "X64_DECODED_ROWS_REBASE", X64_DECODED_ROWS_REBASE;
   "X64_ELF_BYTES_AT_EQ", X64_ELF_BYTES_AT_EQ;
   "X64_ELF_INSTALLED_TEXT_LOADED", X64_ELF_INSTALLED_TEXT_LOADED;
   "X64_ELF_CHECKER_NUMERIC_EXECUTION", X64_ELF_CHECKER_NUMERIC_EXECUTION;
   "X64_ELF_CHECKER_BYTES_NUMERIC_EXECUTION", X64_ELF_CHECKER_BYTES_NUMERIC_EXECUTION;
   "X64_ELF_REBUILD_NUMERIC_EXECUTION", X64_ELF_REBUILD_NUMERIC_EXECUTION;
   "X64_ABI_STATE_OVERLAY_INV", X64_ABI_STATE_OVERLAY_INV;
   "X64_ELF_ABI_NUMERIC_EXECUTION", X64_ELF_ABI_NUMERIC_EXECUTION ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 ELF checker exec theorem: " ^ name);
      Printf.printf "[X64 ELF CHECKER EXEC VERIFIED] %s\n%!" name)
    x64_elf_checker_exec_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_elf_checker_exec";;
