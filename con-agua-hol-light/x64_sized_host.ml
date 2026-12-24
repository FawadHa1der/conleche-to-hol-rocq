(* ========================================================================= *)
(* x64_sized_host.ml: Faithful HOL Light port of `X64SizedHost.v` and        *)
(* `X64SizedImage.v` — constructing a verified static `x64_host` directly    *)
(* from instruction byte widths, proving compositional chunk laws, exposing  *)
(* exact fetch witnesses (`X64_SIZED_FETCH_WITNESS`), lifting row-wise byte  *)
(* decodings to `x64_image_encoding` (`X64_SIZED_IMAGE_ENCODING`), and       *)
(* closing the end-to-end chain `X64_SIZED_PROGRAM_TO_NUMERIC_EXECUTION`     *)
(* from sized assembly programs all the way to label-free physical byte      *)
(* execution with constructive poststate non-vacuity.                        *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats.                                                      *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open Agua_checker_abi_result;;
open X64_code_overlay;;
open X64_loaded_execution;;
open X64_numeric_execution;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Sized Directives, Byte Prefix Sums, and Layout Invariant          *)
(* (`X64SizedHost.v`)                                                        *)
(* ------------------------------------------------------------------------- *)
let x64_sized_code = new_definition
 `x64_sized_code (xs:(x64_dir#num) list) : x64_dir list = MAP FST xs`;;

let x64_valid_width = new_definition
 `x64_valid_width (dn:x64_dir#num) <=>
    match FST dn with
    | XDirLabel lbl -> SND dn = 0
    | XDirInstr ins -> 1 <= SND dn /\ SND dn <= 15`;;

let x64_label_names = new_recursive_definition list_RECURSION
 `(x64_label_names ([]:(x64_dir#num) list) = ([]:(num list) list)) /\
  (!dn rest. x64_label_names (CONS dn rest) =
     match FST dn with
     | XDirLabel lbl -> CONS lbl (x64_label_names rest)
     | XDirInstr ins -> x64_label_names rest)`;;

let x64_no_dup = new_recursive_definition list_RECURSION
 `(x64_no_dup ([]:(num list) list) <=> T) /\
  (!x xs. x64_no_dup (CONS x xs) <=> ~(MEM x xs) /\ x64_no_dup xs)`;;

let x64_total_bytes = new_recursive_definition list_RECURSION
 `(x64_total_bytes ([]:(x64_dir#num) list) = 0) /\
  (!dn rest. x64_total_bytes (CONS dn rest) = SND dn + x64_total_bytes rest)`;;

let x64_size_before = new_recursive_definition list_RECURSION
 `(!k. x64_size_before ([]:(x64_dir#num) list) k = 0) /\
  (!dn rest k. x64_size_before (CONS dn rest) k =
     match k with
     | 0 -> 0
     | SUC j -> SND dn + x64_size_before rest j)`;;

let x64_sized_pc = new_definition
 `x64_sized_pc (start:num) (xs:(x64_dir#num) list) (k:num) : word64 =
    W64 (start + x64_size_before xs k)`;;

let x64_sized_layout = new_definition
 `x64_sized_layout (start:num) (xs:(x64_dir#num) list) <=>
    ALL x64_valid_width xs /\
    x64_no_dup (x64_label_names xs) /\
    start + x64_total_bytes xs < WORD64_MOD`;;

let X64_SIZE_BEFORE_ZERO = prove
 (`!xs. x64_size_before xs 0 = 0`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[x64_size_before]);;

let X64_SIZED_CODE_APPEND = prove
 (`!xs ys. x64_sized_code (APPEND xs ys) = APPEND (x64_sized_code xs) (x64_sized_code ys)`,
  REWRITE_TAC[x64_sized_code; MAP_APPEND]);;

let X64_SIZED_NAMES_APPEND = prove
 (`!xs ys. x64_label_names (APPEND xs ys) = APPEND (x64_label_names xs) (x64_label_names ys)`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN REWRITE_TAC[APPEND; x64_label_names] THEN
  MP_TAC (ISPEC `h:x64_dir#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN (X_CHOOSE_THEN `d:x64_dir` (X_CHOOSE_THEN `n:num` SUBST1_TAC)) THEN
  REWRITE_TAC[FST] THEN
  SPEC_TAC (`d:x64_dir`, `d:x64_dir`) THEN MATCH_MP_TAC x64_dir_INDUCT THEN
  ASM_REWRITE_TAC[APPEND]);;

let X64_TOTAL_BYTES_APPEND = prove
 (`!xs ys. x64_total_bytes (APPEND xs ys) = x64_total_bytes xs + x64_total_bytes ys`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN ASM_REWRITE_TAC[APPEND; x64_total_bytes; ADD_CLAUSES; ADD_ASSOC]);;

let X64_SIZE_BEFORE_APPEND_L = prove
 (`!xs ys k. k <= LENGTH xs ==> x64_size_before (APPEND xs ys) k = x64_size_before xs k`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH; LE; APPEND] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[X64_SIZE_BEFORE_ZERO];
    GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LENGTH; APPEND; x64_size_before; LE_SUC] THEN
    DISCH_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_SIZE_BEFORE_APPEND_R = prove
 (`!xs ys k. x64_size_before (APPEND xs ys) (LENGTH xs + k) = x64_total_bytes xs + x64_size_before ys k`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[APPEND; LENGTH; ADD_CLAUSES; x64_size_before; x64_total_bytes; ADD_ASSOC]);;

let X64_SIZE_BEFORE_LE_TOTAL = prove
 (`!xs k. x64_size_before xs k <= x64_total_bytes xs`,
  LIST_INDUCT_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[x64_size_before; x64_total_bytes; LE_REFL];
    INDUCT_TAC THEN REWRITE_TAC[x64_size_before; x64_total_bytes; LE_0; LE_ADD_LCANCEL] THEN
    FIRST_X_ASSUM MATCH_ACCEPT_TAC]);;

let X64_SIZE_BEFORE_NEXT = prove
 (`!xs k. k < LENGTH xs ==> x64_size_before xs (SUC k) = x64_size_before xs k + SND (EL k xs)`,
  LIST_INDUCT_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT];
    INDUCT_TAC THEN REWRITE_TAC[LENGTH; LT_SUC; x64_size_before; EL; HD; TL; ADD_CLAUSES] THENL
     [REWRITE_TAC[X64_SIZE_BEFORE_ZERO; ADD_CLAUSES];
      DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ADD_ASSOC]]]);;

let X64_SIZED_PC_NEXT = prove
 (`!start xs k.
     k < LENGTH xs ==>
     x64_sized_pc start xs (SUC k) = w64_offset (x64_sized_pc start xs k) (SND (EL k xs))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_sized_pc; X64_W64_OFFSET_W64] THEN
  MP_TAC (SPECL [`xs:(x64_dir#num) list`; `k:num`] X64_SIZE_BEFORE_NEXT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ADD_ASSOC]);;

let X64_SIZED_UNSIGNED = prove
 (`!start xs k.
     x64_sized_layout start xs ==>
     U64 (x64_sized_pc start xs k) = start + x64_size_before xs k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_sized_layout; x64_sized_pc; U64_W64] THEN
  STRIP_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `start + x64_total_bytes xs` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LE_ADD_LCANCEL; X64_SIZE_BEFORE_LE_TOTAL];
    FIRST_ASSUM ACCEPT_TAC]);;

let X64_SIZED_ADDR_DETERMINES_OFFSET = prove
 (`!start xs j k.
     x64_sized_layout start xs /\
     x64_sized_pc start xs j = x64_sized_pc start xs k ==>
     x64_size_before xs j = x64_size_before xs k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `U64 (x64_sized_pc start xs j) = U64 (x64_sized_pc start xs k)`
    (fun h ->
      ACCEPT_TAC (REWRITE_RULE
        [MATCH_MP (SPECL [`start:num`; `xs:(x64_dir#num) list`; `j:num`] X64_SIZED_UNSIGNED)
                  (ASSUME `x64_sized_layout start xs`);
         MATCH_MP (SPECL [`start:num`; `xs:(x64_dir#num) list`; `k:num`] X64_SIZED_UNSIGNED)
                  (ASSUME `x64_sized_layout start xs`);
         EQ_ADD_LCANCEL] h)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: Label Offsets, Instruction Lookup, and Host Construction          *)
(* ------------------------------------------------------------------------- *)
let x64_label_offset = new_recursive_definition list_RECURSION
 `(!wanted. x64_label_offset ([]:(x64_dir#num) list) wanted = NONE) /\
  (!dn rest wanted. x64_label_offset (CONS dn rest) wanted =
     match FST dn with
     | XDirLabel lbl ->
         if lbl = wanted then SOME 0
         else (match x64_label_offset rest wanted with
               | NONE -> NONE
               | SOME z -> SOME (SND dn + z))
     | XDirInstr ins ->
         (match x64_label_offset rest wanted with
          | NONE -> NONE
          | SOME z -> SOME (SND dn + z)))`;;

let x64_sized_labels = new_definition
 `x64_sized_labels (start:num) (xs:(x64_dir#num) list) (name:num list) : word64 =
    match x64_label_offset xs name with
    | SOME z -> W64 (start + z)
    | NONE -> W64 (WORD64_MOD - 1)`;;

let x64_instr_at_offset = new_recursive_definition list_RECURSION
 `(!z. x64_instr_at_offset ([]:(x64_dir#num) list) z = NONE) /\
  (!dn rest z. x64_instr_at_offset (CONS dn rest) z =
     match FST dn with
     | XDirLabel lbl ->
         if SND dn <= z then x64_instr_at_offset rest (z - SND dn) else NONE
     | XDirInstr ins ->
         if z = 0 then SOME (ins, SND dn)
         else if SND dn <= z then x64_instr_at_offset rest (z - SND dn) else NONE)`;;

let x64_sized_fetch = new_definition
 `x64_sized_fetch (start:num) (xs:(x64_dir#num) list) (p:word64) : (x64_instr#word64) option =
    if start <= U64 p then
      match x64_instr_at_offset xs (U64 p - start) with
      | SOME (op, n) -> SOME (op, w64_offset p n)
      | NONE -> NONE
    else NONE`;;

let x64_sized_exec = new_definition
 `x64_sized_exec (start:num) (xs:(x64_dir#num) list) : x64_exec =
    MK_x64_exec (x64_sized_labels start xs) (x64_sized_fetch start xs)`;;

let X64_SIZED_LABEL_IN = prove
 (`!xs k name.
     k < LENGTH xs /\ FST (EL k xs) = XDirLabel name ==>
     MEM name (x64_label_names xs)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT];
    INDUCT_TAC THEN GEN_TAC THEN
    REWRITE_TAC[LENGTH; LT_SUC; EL; HD; TL; x64_label_names] THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[MEM];
      STRIP_TAC THEN
      MP_TAC (ISPEC `h:x64_dir#num` PAIR_SURJECTIVE) THEN
      DISCH_THEN (X_CHOOSE_THEN `d:x64_dir` (X_CHOOSE_THEN `n:num` SUBST1_TAC)) THEN
      REWRITE_TAC[FST] THEN
      SPEC_TAC (`d:x64_dir`, `d:x64_dir`) THEN MATCH_MP_TAC x64_dir_INDUCT THEN
      CONJ_TAC THEN GEN_TAC THEN REWRITE_TAC[MEM] THENL
       [DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        EXISTS_TAC `k:num` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        EXISTS_TAC `k:num` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]]);;

let X64_SIZED_LABEL_OFFSET = prove
 (`!xs k name.
     x64_no_dup (x64_label_names xs) /\
     k < LENGTH xs /\ FST (EL k xs) = XDirLabel name ==>
     x64_label_offset xs name = SOME (x64_size_before xs k)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT];
    INDUCT_TAC THEN GEN_TAC THEN
    REWRITE_TAC[LENGTH; LT_SUC; EL; HD; TL; x64_label_names; x64_label_offset; x64_size_before] THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC (ISPEC `h:x64_dir#num` PAIR_SURJECTIVE) THEN
      DISCH_THEN (X_CHOOSE_THEN `d:x64_dir` (X_CHOOSE_THEN `w:num` SUBST1_TAC)) THEN
      REWRITE_TAC[FST; SND] THEN
      SPEC_TAC (`d:x64_dir`, `d:x64_dir`) THEN MATCH_MP_TAC x64_dir_INDUCT THEN
      CONJ_TAC THEN GEN_TAC THEN REWRITE_TAC[] THENL
       [REWRITE_TAC[x64_no_dup] THEN STRIP_TAC THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THENL
         [SUBGOAL_THEN `MEM (name:num list) (x64_label_names t)` ASSUME_TAC THENL
           [MATCH_MP_TAC X64_SIZED_LABEL_IN THEN EXISTS_TAC `k:num` THEN
            CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            UNDISCH_TAC `~(MEM (a:num list) (x64_label_names t))` THEN ASM_REWRITE_TAC[]];
          FIRST_X_ASSUM (MP_TAC o SPECL [`k:num`; `name:num list`]) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
        STRIP_TAC THEN
        FIRST_X_ASSUM (MP_TAC o SPECL [`k:num`; `name:num list`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]]]);;

let X64_SIZED_SCAN_AT = prove
 (`!xs k op.
     ALL x64_valid_width xs /\
     k < LENGTH xs /\ FST (EL k xs) = XDirInstr op ==>
     x64_instr_at_offset xs (x64_size_before xs k) = SOME (op, SND (EL k xs))`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT];
    INDUCT_TAC THEN GEN_TAC THEN
    REWRITE_TAC[ALL; LENGTH; LT_SUC; EL; HD; TL; x64_size_before; x64_instr_at_offset] THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC (ISPEC `h:x64_dir#num` PAIR_SURJECTIVE) THEN
      DISCH_THEN (X_CHOOSE_THEN `d:x64_dir` (X_CHOOSE_THEN `w:num` SUBST1_TAC)) THEN
      REWRITE_TAC[x64_valid_width; FST; SND] THEN
      SPEC_TAC (`d:x64_dir`, `d:x64_dir`) THEN MATCH_MP_TAC x64_dir_INDUCT THEN
      CONJ_TAC THEN GEN_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THENL
       [REWRITE_TAC[LE_ADD; ADD_SUB2] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        SUBGOAL_THEN `~(w + x64_size_before t k = 0)` ASSUME_TAC THENL
         [REWRITE_TAC[ADD_EQ_0] THEN STRIP_TAC THEN
          UNDISCH_TAC `1 <= w` THEN ASM_REWRITE_TAC[LE; ONE; NOT_SUC];
          ASM_REWRITE_TAC[LE_ADD; ADD_SUB2] THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]]]);;

let X64_SIZED_SCAN_WITNESS = prove
 (`!xs z op n.
     x64_instr_at_offset xs z = SOME (op, n) ==>
     ?k. k < LENGTH xs /\ EL k xs = (XDirInstr op, n) /\ z = x64_size_before xs k`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[x64_instr_at_offset; distinctness "option"];
    REPEAT GEN_TAC THEN
    MP_TAC (ISPEC `h:x64_dir#num` PAIR_SURJECTIVE) THEN
    DISCH_THEN (X_CHOOSE_THEN `d:x64_dir` (X_CHOOSE_THEN `w:num` SUBST1_TAC)) THEN
    REWRITE_TAC[x64_instr_at_offset; FST; SND] THEN
    SPEC_TAC (`d:x64_dir`, `d:x64_dir`) THEN MATCH_MP_TAC x64_dir_INDUCT THEN
    CONJ_TAC THEN GEN_TAC THEN REWRITE_TAC[] THENL
     [COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"] THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPECL [`z - w`; `op:x64_instr`; `n:num`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `SUC k` THEN
      ASM_REWRITE_TAC[LENGTH; LT_SUC; EL; TL; x64_size_before; SND] THEN
      ONCE_REWRITE_TAC[GSYM (ASSUME `z - w = x64_size_before t k`)] THEN
      ONCE_REWRITE_TAC[ADD_SYM] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC;
      COND_CASES_TAC THEN REWRITE_TAC[] THENL
       [REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN STRIP_TAC THEN
        EXISTS_TAC `0` THEN
        ASM_REWRITE_TAC[LENGTH; LT_0; EL; HD; x64_size_before];
        COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"] THEN
        DISCH_TAC THEN
        FIRST_X_ASSUM (MP_TAC o SPECL [`z - w`; `op:x64_instr`; `n:num`]) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `SUC k` THEN
        ASM_REWRITE_TAC[LENGTH; LT_SUC; EL; TL; x64_size_before; SND] THEN
        ONCE_REWRITE_TAC[GSYM (ASSUME `z - w = x64_size_before t k`)] THEN
        ONCE_REWRITE_TAC[ADD_SYM] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC]]]);;

let X64_SIZED_FETCH_AT = prove
 (`!start xs k op.
     x64_sized_layout start xs /\
     k < LENGTH xs /\ FST (EL k xs) = XDirInstr op ==>
     x64_fetch (x64_sized_exec start xs) (x64_sized_pc start xs k) =
       SOME (op, x64_sized_pc start xs (SUC k))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[x64_sized_exec; x64_fetch; x64_sized_fetch] THEN
  MP_TAC (SPECL [`start:num`; `xs:(x64_dir#num) list`; `k:num`] X64_SIZED_UNSIGNED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LE_ADD; ADD_SUB2] THEN
  MP_TAC (SPECL [`xs:(x64_dir#num) list`; `k:num`; `op:x64_instr`] X64_SIZED_SCAN_AT) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `x64_sized_layout start xs` THEN REWRITE_TAC[x64_sized_layout] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
    MP_TAC (SPECL [`start:num`; `xs:(x64_dir#num) list`; `k:num`] X64_SIZED_PC_NEXT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let X64_SIZED_FETCH_WITNESS = prove
 (`!start xs p op npc.
     x64_sized_layout start xs /\
     x64_fetch (x64_sized_exec start xs) p = SOME (op, npc) ==>
     ?k n. k < LENGTH xs /\ EL k xs = (XDirInstr op, n) /\
           1 <= n /\ n <= 15 /\
           p = x64_sized_pc start xs k /\ npc = w64_offset p n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_sized_exec; x64_fetch; x64_sized_fetch] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `q:x64_instr#num` ASSUME_TAC)
    (ISPEC `x64_instr_at_offset xs (U64 p - start)` (cases "option")) THENL
   [ASM_REWRITE_TAC[distinctness "option"];
    MP_TAC (ISPEC `q:x64_instr#num` PAIR_SURJECTIVE) THEN
    DISCH_THEN (X_CHOOSE_THEN `ins:x64_instr` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THEN
    ASM_REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN STRIP_TAC THEN
    MP_TAC (SPECL [`xs:(x64_dir#num) list`; `U64 p - start`; `ins:x64_instr`; `n:num`]
              X64_SIZED_SCAN_WITNESS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `n:num`] THEN
    SUBGOAL_THEN `1 <= n /\ n <= 15` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `x64_sized_layout start xs` THEN
      REWRITE_TAC[x64_sized_layout; GSYM ALL_EL] THEN
      DISCH_THEN (MP_TAC o SPEC `k:num` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[x64_valid_width; FST; SND];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[x64_sized_pc] THEN
    SUBGOAL_THEN `start + x64_size_before xs k = U64 p` SUBST1_TAC THENL
     [SUBGOAL_THEN `x64_size_before xs k = U64 p - start` SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
        ONCE_REWRITE_TAC[ADD_SYM] THEN MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC];
      CONV_TAC SYM_CONV THEN MATCH_ACCEPT_TAC W64_U64]]);;

(* Capstone 1: Static Host construction (`X64SizedHost.programHost`) *)
let X64_PROGRAM_HOST = prove
 (`!prog start xs.
     x64_sized_layout start xs /\ x64_sized_code xs = prog ==>
     x64_host prog (x64_sized_pc start xs) (x64_sized_exec start xs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_sized_code] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[x64_host; LENGTH_MAP] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `FST (EL k (xs:(x64_dir#num) list)) = XDirLabel lbl` ASSUME_TAC THENL
     [MP_TAC (ISPECL [`FST:(x64_dir#num)->x64_dir`; `k:num`; `xs:(x64_dir#num) list`] EL_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN (ACCEPT_TAC o SYM); ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[x64_sized_exec; x64_labels; x64_sized_labels; x64_sized_pc] THEN
      MP_TAC (SPECL [`xs:(x64_dir#num) list`; `k:num`; `lbl:num list`] X64_SIZED_LABEL_OFFSET) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `x64_sized_layout start xs` THEN REWRITE_TAC[x64_sized_layout] THEN
        STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
      MP_TAC (SPECL [`start:num`; `xs:(x64_dir#num) list`; `k:num`] X64_SIZED_PC_NEXT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `SND (EL k (xs:(x64_dir#num) list)) = 0` SUBST1_TAC THENL
       [UNDISCH_TAC `x64_sized_layout start xs` THEN REWRITE_TAC[x64_sized_layout; GSYM ALL_EL] THEN
        DISCH_THEN (MP_TAC o SPEC `k:num` o CONJUNCT1) THEN
        ASM_REWRITE_TAC[x64_valid_width];
        MATCH_ACCEPT_TAC W64_OFFSET_0]];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `FST (EL k (xs:(x64_dir#num) list)) = XDirInstr ins` ASSUME_TAC THENL
     [MP_TAC (ISPECL [`FST:(x64_dir#num)->x64_dir`; `k:num`; `xs:(x64_dir#num) list`] EL_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN (ACCEPT_TAC o SYM);
      MATCH_MP_TAC X64_SIZED_FETCH_AT THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: Sized Image Encoding (`X64SizedImage.v`) and End-to-End Chain     *)
(* ------------------------------------------------------------------------- *)
let x64_decoded_row = new_definition
 `x64_decoded_row (decode_at:((num list)->word64)->(num list)->word64->byte8 list->(x64_instr#num) option)
                  (symbols:(num list)->word64) (image:word64->byte8 option)
                  (p:word64) (op:x64_instr) (n:num) <=>
    ?bs. LENGTH bs = n /\ x64_bytes_at image p bs /\
         (!suffix. decode_at symbols (x64_target_name op) p (APPEND bs suffix) = SOME (op, n))`;;

let x64_decoded_rows = new_definition
 `x64_decoded_rows decode_at symbols image start xs <=>
    !k op n. k < LENGTH xs /\ EL k xs = (XDirInstr op, n) ==>
             x64_decoded_row decode_at symbols image (x64_sized_pc start xs k) op n`;;

let x64_transfer_name = new_definition
 `x64_transfer_name (exe:x64_exec) (p:word64) : num list =
    match x64_fetch exe p with
    | SOME (op, npc) -> x64_target_name op
    | NONE -> ([]:num list)`;;

let x64_checker_decode = new_definition
 `x64_checker_decode
    (decode_at:((num list)->word64)->(num list)->word64->byte8 list->(x64_instr#num) option)
    (exe:x64_exec) (p:word64) (bs:byte8 list) : (x64_instr#num) option =
    decode_at (x64_labels exe) (x64_transfer_name exe p) p bs`;;

let X64_DECODED_ROWS_APPEND = prove
 (`!decode_at symbols image start xs ys.
     x64_decoded_rows decode_at symbols image start xs /\
     x64_decoded_rows decode_at symbols image (start + x64_total_bytes xs) ys ==>
     x64_decoded_rows decode_at symbols image start (APPEND xs ys)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_decoded_rows; LENGTH_APPEND] THEN
  DISCH_THEN (fun h ->
    let hl = CONJUNCT1 h and hr = CONJUNCT2 h in
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `k < LENGTH (xs:(x64_dir#num) list)` THENL
     [SUBGOAL_THEN `x64_sized_pc start (APPEND xs ys) k = x64_sized_pc start xs k` SUBST1_TAC THENL
       [REWRITE_TAC[x64_sized_pc] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC X64_SIZE_BEFORE_APPEND_L THEN MATCH_MP_TAC LT_IMP_LE THEN
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC hl THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          SUBGOAL_THEN `EL k (APPEND xs ys) = EL k (xs:(x64_dir#num) list)` (fun heq ->
            UNDISCH_TAC `EL k (APPEND xs ys) = (XDirInstr op, (n:num))` THEN
            REWRITE_TAC[heq] THEN DISCH_THEN ACCEPT_TAC) THEN
          MATCH_MP_TAC EL_APPEND_L THEN FIRST_ASSUM ACCEPT_TAC]];
      SUBGOAL_THEN `LENGTH (xs:(x64_dir#num) list) <= k` ASSUME_TAC THENL
       [UNDISCH_TAC `~(k < LENGTH (xs:(x64_dir#num) list))` THEN REWRITE_TAC[NOT_LT]; ALL_TAC] THEN
      SUBGOAL_THEN `k = LENGTH (xs:(x64_dir#num) list) + (k - LENGTH xs)` ASSUME_TAC THENL
       [ONCE_REWRITE_TAC[ADD_SYM] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `k - LENGTH (xs:(x64_dir#num) list) < LENGTH (ys:(x64_dir#num) list)` ASSUME_TAC THENL
       [SUBGOAL_THEN `LENGTH (xs:(x64_dir#num) list) + (k - LENGTH xs) < LENGTH xs + LENGTH (ys:(x64_dir#num) list)` MP_TAC THENL
         [ONCE_REWRITE_TAC[GSYM (ASSUME `k = LENGTH (xs:(x64_dir#num) list) + (k - LENGTH xs)`)] THEN
          FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[LT_ADD_LCANCEL]]; ALL_TAC] THEN
      SUBGOAL_THEN `EL (k - LENGTH (xs:(x64_dir#num) list)) ys = (XDirInstr op, (n:num))` ASSUME_TAC THENL
       [TRANS_TAC EQ_TRANS `EL (LENGTH (xs:(x64_dir#num) list) + (k - LENGTH xs)) (APPEND xs ys)` THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN MATCH_ACCEPT_TAC EL_APPEND_R;
          ONCE_REWRITE_TAC[GSYM (ASSUME `k = LENGTH (xs:(x64_dir#num) list) + (k - LENGTH xs)`)] THEN
          FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
      SUBGOAL_THEN `x64_sized_pc start (APPEND xs ys) k =
                    x64_sized_pc (start + x64_total_bytes xs) ys (k - LENGTH xs)` SUBST1_TAC THENL
       [REWRITE_TAC[x64_sized_pc; GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[GSYM X64_SIZE_BEFORE_APPEND_R] THEN AP_TERM_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC hr THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]));;

let X64_DECODED_FETCH = prove
 (`!decode_at image exe p op npc n.
     x64_fetch exe p = SOME (op, npc) /\
     npc = w64_offset p n /\
     1 <= n /\ n <= 15 /\
     x64_decoded_row decode_at (x64_labels exe) image p op n ==>
     x64_encoded image (x64_checker_decode decode_at exe) p op npc`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_decoded_row; x64_encoded; x64_checker_decode; x64_transfer_name] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `bs:byte8 list` STRIP_ASSUME_TAC))))) THEN
  EXISTS_TAC `bs:byte8 list` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `1 <= n` THEN REWRITE_TAC[ONE; LE_SUC_LT]);;

(* Capstone 2: Sized Image Encoding (`X64SizedImage.sized_image_encoding`) *)
let X64_SIZED_IMAGE_ENCODING = prove
 (`!decode_at start xs image.
     x64_sized_layout start xs /\
     x64_decoded_rows decode_at (x64_sized_labels start xs) image start xs ==>
     x64_image_encoding image (x64_checker_decode decode_at (x64_sized_exec start xs))
                        (x64_sized_exec start xs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_image_encoding; x64_decoded_rows] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`start:num`; `xs:(x64_dir#num) list`; `p:word64`; `ins:x64_instr`; `npc:word64`]
            X64_SIZED_FETCH_WITNESS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC X64_DECODED_FETCH THEN EXISTS_TAC `n:num` THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[x64_sized_exec; x64_labels] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* Capstone 3: End-to-end lifting from a sized assembly program to label-free
   live-memory numeric execution with constructive poststate non-vacuity *)
let X64_SIZED_PROGRAM_TO_NUMERIC_EXECUTION = prove
 (`!decode_at start xs image nd nt P Q d p.
     x64_sized_layout start xs /\
     x64_decoded_rows decode_at (x64_sized_labels start xs) image start xs /\
     x64_loaded_image image (x64_dmem d) /\
     x64_numeric_compatible (x64_sized_labels start xs)
       (x64_checker_decode decode_at (x64_sized_exec start xs)) nd nt /\
     (!x y. P x /\ x64_state_overlay image x y ==> Q y) /\
     x64_ev (x64_sized_exec start xs) P (MK_x64_state (x64_hidden image d) p) ==>
     x64_terminates (x64_numeric_step nd nt) Q (MK_x64_state d p) /\ (?t. Q t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC X64_HIDDEN_TO_NUMERIC_EXECUTION THEN
  MAP_EVERY EXISTS_TAC
    [`image:word64->byte8 option`;
     `x64_checker_decode decode_at (x64_sized_exec start xs)`;
     `x64_sized_exec start xs`;
     `P:x64_state->bool`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC X64_SIZED_IMAGE_ENCODING THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN `x64_labels (x64_sized_exec start xs) = x64_sized_labels start xs` SUBST1_TAC THENL
     [REWRITE_TAC[x64_sized_exec; x64_labels]; FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_sized_host_theorems =
 [ "X64_SIZE_BEFORE_ZERO", X64_SIZE_BEFORE_ZERO;
   "X64_SIZED_CODE_APPEND", X64_SIZED_CODE_APPEND;
   "X64_SIZED_NAMES_APPEND", X64_SIZED_NAMES_APPEND;
   "X64_TOTAL_BYTES_APPEND", X64_TOTAL_BYTES_APPEND;
   "X64_SIZE_BEFORE_APPEND_L", X64_SIZE_BEFORE_APPEND_L;
   "X64_SIZE_BEFORE_APPEND_R", X64_SIZE_BEFORE_APPEND_R;
   "X64_SIZE_BEFORE_LE_TOTAL", X64_SIZE_BEFORE_LE_TOTAL;
   "X64_SIZE_BEFORE_NEXT", X64_SIZE_BEFORE_NEXT;
   "X64_SIZED_PC_NEXT", X64_SIZED_PC_NEXT;
   "X64_SIZED_UNSIGNED", X64_SIZED_UNSIGNED;
   "X64_SIZED_ADDR_DETERMINES_OFFSET", X64_SIZED_ADDR_DETERMINES_OFFSET;
   "X64_SIZED_LABEL_IN", X64_SIZED_LABEL_IN;
   "X64_SIZED_LABEL_OFFSET", X64_SIZED_LABEL_OFFSET;
   "X64_SIZED_SCAN_AT", X64_SIZED_SCAN_AT;
   "X64_SIZED_SCAN_WITNESS", X64_SIZED_SCAN_WITNESS;
   "X64_SIZED_FETCH_AT", X64_SIZED_FETCH_AT;
   "X64_SIZED_FETCH_WITNESS", X64_SIZED_FETCH_WITNESS;
   "X64_PROGRAM_HOST", X64_PROGRAM_HOST;
   "X64_DECODED_ROWS_APPEND", X64_DECODED_ROWS_APPEND;
   "X64_DECODED_FETCH", X64_DECODED_FETCH;
   "X64_SIZED_IMAGE_ENCODING", X64_SIZED_IMAGE_ENCODING;
   "X64_SIZED_PROGRAM_TO_NUMERIC_EXECUTION", X64_SIZED_PROGRAM_TO_NUMERIC_EXECUTION ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 sized host theorem: " ^ name);
      Printf.printf "[X64 SIZED HOST VERIFIED] %s\n%!" name)
    x64_sized_host_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_sized_host";;
