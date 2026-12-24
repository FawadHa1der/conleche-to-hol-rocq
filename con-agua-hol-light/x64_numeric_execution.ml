(* ========================================================================= *)
(* x64_numeric_execution.ml: Faithful HOL Light port of `X64DecodeRebase.v`, *)
(* `X64NumericDecode.v`, and `X64NumericExecution.v` — label-free physical   *)
(* x86-64 execution directly from live memory bytes without any symbol table,*)
(* instruction map, or static code image.                                    *)
(*                                                                           *)
(* Proves:                                                                   *)
(*   - Label erasure (`x64_transfer`, `x64_target_name`, `x64_erase`) and    *)
(*     exact semantic equivalence (`X64_ERASE_INTERP`)                       *)
(*   - Modular 64-bit relative addressing & PIE load-bias rebase invariance  *)
(*     (`X64_RELATIVE_ADDRESS`, `X64_REBASE_ADDRESS`, `X64_REBASE_ADDRESS_W64`, *)
(*      `X64_RELATIVE_REBASE`)                                               *)
(*   - Little-endian signed displacement decoding (`x64_unsigned_le`,        *)
(*     `x64_signed_le_w64`, `x64_displacement_target`, `x64_relative`),      *)
(*     prefix stability (`X64_UNSIGNED_LE_PREFIX`, `X64_SIGNED_LE_W64_PREFIX`, *)
(*     `X64_RELATIVE_PREFIX`), and label-free transfer decoding              *)
(*     (`X64_NUMERIC_RELATIVE`, `X64_NUMERIC_CONDITION`)                     *)
(*   - Label-free physical machine step (`x64_numeric_step`), inductive      *)
(*     termination (`x64_terminates`), monotonicity & constructive           *)
(*     non-vacuity (`X64_NUMERIC_STEP_AS_STEP_ALL`, `X64_NUMERIC_STEP_MONO`, *)
(*     `X64_NUMERIC_STEP_NONEMPTY`, `X64_NUMERIC_TERMINATES_NONEMPTY`),      *)
(*     lifting from loaded execution (`X64_NUMERIC_STEP`,                    *)
(*     `X64_NUMERIC_EXECUTION`), and the end-to-end capstone                 *)
(*     `X64_HIDDEN_TO_NUMERIC_EXECUTION` from static symbolic assembly to    *)
(*     label-free live-memory execution with guaranteed reachable poststate. *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats.                                                      *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open Agua_checker_abi_result;;
open X64_execution_bound;;
open X64_code_overlay;;
open X64_loaded_execution;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Instruction Transfer Classification and Label Erasure             *)
(* (`X64DecodeRebase.transfer`, `X64SizedImage.targetName`,                  *)
(*  `X64NumericDecode.erase`, `X64NumericExecution.erase_interp`)            *)
(* ------------------------------------------------------------------------- *)
let x64_transfer = new_recursive_definition x64_instr_RECURSION
 `(!dst src. x64_transfer (XMov64 dst src) = F) /\
  (!dst src. x64_transfer (XMov32 dst src) = F) /\
  (!dst src. x64_transfer (XMovZX8 dst src) = F) /\
  (!dst src. x64_transfer (XMov8 dst src) = F) /\
  (!dst src. x64_transfer (XLea dst src) = F) /\
  (!op dst src. x64_transfer (XBin op dst src) = F) /\
  (!a b. x64_transfer (XCmp a b) = F) /\
  (!dst src. x64_transfer (XIMul dst src) = F) /\
  (!src. x64_transfer (XMul src) = F) /\
  (!sh dst cnt. x64_transfer (XShift sh dst cnt) = F) /\
  (!cc dst src. x64_transfer (XCmov cc dst src) = F) /\
  (!src. x64_transfer (XPush src) = F) /\
  (!dst. x64_transfer (XPop dst) = F) /\
  (!tgt. x64_transfer (XJump tgt) = T) /\
  (!cc tgt. x64_transfer (XJumpIf cc tgt) = T) /\
  (!tgt. x64_transfer (XCall tgt) = T) /\
  (x64_transfer XRet = F)`;;

let x64_target_name = new_recursive_definition x64_instr_RECURSION
 `(!dst src. x64_target_name (XMov64 dst src) = ([]:num list)) /\
  (!dst src. x64_target_name (XMov32 dst src) = ([]:num list)) /\
  (!dst src. x64_target_name (XMovZX8 dst src) = ([]:num list)) /\
  (!dst src. x64_target_name (XMov8 dst src) = ([]:num list)) /\
  (!dst src. x64_target_name (XLea dst src) = ([]:num list)) /\
  (!op dst src. x64_target_name (XBin op dst src) = ([]:num list)) /\
  (!a b. x64_target_name (XCmp a b) = ([]:num list)) /\
  (!dst src. x64_target_name (XIMul dst src) = ([]:num list)) /\
  (!src. x64_target_name (XMul src) = ([]:num list)) /\
  (!sh dst cnt. x64_target_name (XShift sh dst cnt) = ([]:num list)) /\
  (!cc dst src. x64_target_name (XCmov cc dst src) = ([]:num list)) /\
  (!src. x64_target_name (XPush src) = ([]:num list)) /\
  (!dst. x64_target_name (XPop dst) = ([]:num list)) /\
  (!tgt. x64_target_name (XJump tgt) = tgt) /\
  (!cc tgt. x64_target_name (XJumpIf cc tgt) = tgt) /\
  (!tgt. x64_target_name (XCall tgt) = tgt) /\
  (x64_target_name XRet = ([]:num list))`;;

let x64_erase = new_recursive_definition x64_instr_RECURSION
 `(!dst src. x64_erase (XMov64 dst src) = XMov64 dst src) /\
  (!dst src. x64_erase (XMov32 dst src) = XMov32 dst src) /\
  (!dst src. x64_erase (XMovZX8 dst src) = XMovZX8 dst src) /\
  (!dst src. x64_erase (XMov8 dst src) = XMov8 dst src) /\
  (!dst src. x64_erase (XLea dst src) = XLea dst src) /\
  (!op dst src. x64_erase (XBin op dst src) = XBin op dst src) /\
  (!a b. x64_erase (XCmp a b) = XCmp a b) /\
  (!dst src. x64_erase (XIMul dst src) = XIMul dst src) /\
  (!src. x64_erase (XMul src) = XMul src) /\
  (!sh dst cnt. x64_erase (XShift sh dst cnt) = XShift sh dst cnt) /\
  (!cc dst src. x64_erase (XCmov cc dst src) = XCmov cc dst src) /\
  (!src. x64_erase (XPush src) = XPush src) /\
  (!dst. x64_erase (XPop dst) = XPop dst) /\
  (!tgt. x64_erase (XJump tgt) = XJump ([]:num list)) /\
  (!cc tgt. x64_erase (XJumpIf cc tgt) = XJumpIf cc ([]:num list)) /\
  (!tgt. x64_erase (XCall tgt) = XCall ([]:num list)) /\
  (x64_erase XRet = XRet)`;;

let X64_ERASE_LOCAL = prove
 (`!op. x64_transfer op = F ==> x64_erase op = op`,
  MATCH_MP_TAC x64_instr_INDUCT THEN REWRITE_TAC[x64_transfer; x64_erase]);;

let X64_ERASE_TRANSFER = prove
 (`!op. x64_transfer (x64_erase op) = x64_transfer op`,
  MATCH_MP_TAC x64_instr_INDUCT THEN REWRITE_TAC[x64_transfer; x64_erase]);;

let X64_ERASE_IDEMPOTENT = prove
 (`!op. x64_erase (x64_erase op) = x64_erase op`,
  MATCH_MP_TAC x64_instr_INDUCT THEN REWRITE_TAC[x64_erase]);;

let X64_ERASE_INTERP = prove
 (`!symbols dest npc op d next jmp.
     (x64_transfer op ==> symbols (x64_target_name op) = dest) ==>
     (x64_interp_all (\s. dest) npc (x64_erase op) d next jmp <=>
      x64_interp_all symbols npc op d next jmp)`,
  REPEAT GEN_TAC THEN SPEC_TAC (`op:x64_instr`, `op:x64_instr`) THEN
  MATCH_MP_TAC x64_instr_INDUCT THEN
  REWRITE_TAC[x64_transfer; x64_target_name; x64_erase; x64_interp_all] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: Modular 64-bit Relative Addressing and Rebase Invariance          *)
(* (`X64DecodeRebase.v`)                                                     *)
(* ------------------------------------------------------------------------- *)
let X64_RELATIVE_ADDRESS = prove
 (`!x width z.
     w64_add (w64_offset (W64 x) width) (W64 z) = W64 (x + width + U64 (W64 z))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[w64_add; X64_W64_OFFSET_W64; U64_W64; W64_ADD_MOD_L; ADD_ASSOC]);;

let X64_REBASE_ADDRESS = prove
 (`!x bias width z.
     w64_add (w64_offset (W64 (x + bias)) width) (W64 z) =
     W64 (U64 (w64_add (w64_offset (W64 x) width) (W64 z)) + bias)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[X64_RELATIVE_ADDRESS; U64_W64; W64_ADD_MOD_L] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN REWRITE_TAC[ADD_ASSOC]);;

let X64_REBASE_ADDRESS_W64 = prove
 (`!x bias width z.
     w64_add (w64_offset (W64 (x + bias)) width) z =
     W64 (U64 (w64_add (w64_offset (W64 x) width) z) + bias)`,
  REPEAT GEN_TAC THEN
  SUBST1_TAC (GSYM (SPEC `z:word64` W64_U64)) THEN
  MATCH_ACCEPT_TAC X64_REBASE_ADDRESS);;

(* ------------------------------------------------------------------------- *)
(* Part 3: Little-Endian Signed Displacement Decoding and Relative Transfers *)
(* (`X64DecodeRM.v`, `X64DecodeChecker.v`, `X64DecodeRebase.v`,              *)
(*  `X64NumericDecode.v`)                                                    *)
(* ------------------------------------------------------------------------- *)
let x64_unsigned_le = new_recursive_definition num_RECURSION
 `(!(xs:byte8 list). x64_unsigned_le 0 xs = SOME 0) /\
  (!k (xs:byte8 list). x64_unsigned_le (SUC k) xs =
     match xs with
     | [] -> NONE
     | CONS b tail ->
         match x64_unsigned_le k tail with
         | NONE -> NONE
         | SOME v -> SOME (U8 b + 256 * v))`;;

let x64_signed_le_w64 = new_definition
 `x64_signed_le_w64 (width:num) (xs:byte8 list) : word64 option =
    if width = 1 \/ width = 4 \/ width = 8 then
      let size = 2 EXP (8 * width) in
      match x64_unsigned_le width xs with
      | NONE -> NONE
      | SOME v ->
          SOME (if v < size DIV 2 then W64 v else W64 ((WORD64_MOD - size) + v))
    else NONE`;;

let x64_displacement_target = new_definition
 `x64_displacement_target (p:word64) (width:num) (disp_w:num) (xs:byte8 list) : word64 =
    match x64_signed_le_w64 disp_w xs with
    | SOME z -> w64_add (w64_offset p width) z
    | NONE -> W64 0`;;

let x64_relative = new_definition
 `x64_relative (symbols:(num list)->word64) (name:num list) (pc:word64)
               (mk:(num list)->x64_instr) (width:num) (disp_w:num) (xs:byte8 list)
               : (x64_instr#num) option =
    match x64_signed_le_w64 disp_w xs with
    | SOME z ->
        if w64_add (w64_offset pc width) z = symbols name
        then SOME (mk name, width)
        else NONE
    | NONE -> NONE`;;

let x64_relative_cond = new_definition
 `x64_relative_cond (decode_cond:num->x64_cond option)
                    (symbols:(num list)->word64) (name:num list) (pc:word64)
                    (cc:num) (width:num) (disp_w:num) (xs:byte8 list)
                    : (x64_instr#num) option =
    match decode_cond cc with
    | SOME c -> x64_relative symbols name pc (XJumpIf c) width disp_w xs
    | NONE -> NONE`;;

let X64_UNSIGNED_LE_PREFIX = prove
 (`!k bs suffix v.
     x64_unsigned_le k bs = SOME v ==>
     x64_unsigned_le k (APPEND bs suffix) = SOME v`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[x64_unsigned_le];
    LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[x64_unsigned_le; APPEND] THENL
     [REWRITE_TAC[distinctness "option"];
      DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `u:num` ASSUME_TAC)
        (ISPEC `x64_unsigned_le k t` (cases "option")) THENL
       [ASM_REWRITE_TAC[distinctness "option"];
        ASM_REWRITE_TAC[injectivity "option"] THEN DISCH_TAC THEN
        FIRST_X_ASSUM (MP_TAC o SPECL [`t:byte8 list`; `suffix:byte8 list`; `u:num`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_REWRITE_TAC[]]]]);;

let X64_SIGNED_LE_W64_PREFIX = prove
 (`!w bs suffix z.
     x64_signed_le_w64 w bs = SOME z ==>
     x64_signed_le_w64 w (APPEND bs suffix) = SOME z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_signed_le_w64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `v:num` ASSUME_TAC)
    (ISPEC `x64_unsigned_le w bs` (cases "option")) THENL
   [ASM_REWRITE_TAC[distinctness "option"];
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC (SPECL [`w:num`; `bs:byte8 list`; `suffix:byte8 list`; `v:num`]
              X64_UNSIGNED_LE_PREFIX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[]]);;

let X64_RELATIVE_SOUND = prove
 (`!symbols name p mk n k bytes decoded.
     x64_relative symbols name p mk n k bytes = SOME decoded ==>
     ?z. x64_signed_le_w64 k bytes = SOME z /\
         w64_add (w64_offset p n) z = symbols name /\
         decoded = (mk name, n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_relative] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `z:word64` ASSUME_TAC)
    (ISPEC `x64_signed_le_w64 k bytes` (cases "option")) THENL
   [ASM_REWRITE_TAC[distinctness "option"];
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"] THEN
    REWRITE_TAC[injectivity "option"] THEN DISCH_TAC THEN
    EXISTS_TAC `z:word64` THEN ASM_REWRITE_TAC[]]);;

let X64_RELATIVE_PREFIX = prove
 (`!symbols name pc mk w dw bs suffix res.
     x64_relative symbols name pc mk w dw bs = SOME res ==>
     x64_relative symbols name pc mk w dw (APPEND bs suffix) = SOME res`,
  REPEAT GEN_TAC THEN DISCH_THEN (MP_TAC o MATCH_MP X64_RELATIVE_SOUND) THEN
  DISCH_THEN (X_CHOOSE_THEN `z:word64` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[x64_relative] THEN
  MP_TAC (SPECL [`dw:num`; `bs:byte8 list`; `suffix:byte8 list`; `z:word64`]
            X64_SIGNED_LE_W64_PREFIX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[]);;

let X64_RELATIVE_REBASE = prove
 (`!a b name x bias mk width dw bytes op n.
     x64_transfer (mk name) /\
     x64_relative a name (W64 x) mk width dw bytes = SOME (op, n) /\
     (x64_transfer op ==> b name = W64 (U64 (a name) + bias)) ==>
     x64_relative b name (W64 (x + bias)) mk width dw bytes = SOME (op, n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP X64_RELATIVE_SOUND) ASSUME_TAC)) THEN
  DISCH_THEN (X_CHOOSE_THEN `z:word64` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o REWRITE_RULE[PAIR_EQ])))) THEN
  DISCH_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC) THEN
  REWRITE_TAC[x64_relative] THEN ASM_REWRITE_TAC[X64_REBASE_ADDRESS_W64] THEN
  SUBGOAL_THEN `b (name:num list) = W64 (U64 (a name) + bias)` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[]]);;

let X64_NUMERIC_RELATIVE = prove
 (`!symbols name p mk width k xs op n.
     x64_target_name (mk name) = name /\
     x64_erase (mk name) = mk [] /\
     x64_relative symbols name p mk width k xs = SOME (op, n) ==>
     x64_relative (\s. x64_displacement_target p width k xs) [] p mk width k xs =
       SOME (x64_erase op, n) /\
     (x64_transfer op ==> symbols (x64_target_name op) = x64_displacement_target p width k xs)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o MATCH_MP X64_RELATIVE_SOUND))) THEN
  DISCH_THEN (X_CHOOSE_THEN `z:word64` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o REWRITE_RULE[PAIR_EQ])))) THEN
  DISCH_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC) THEN
  REWRITE_TAC[x64_relative; x64_displacement_target] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  FIRST_ASSUM ACCEPT_TAC);;

let X64_NUMERIC_CONDITION = prove
 (`!decode_cond symbols name p cc width k xs op n.
     x64_relative_cond decode_cond symbols name p cc width k xs = SOME (op, n) ==>
     x64_relative_cond decode_cond (\s. x64_displacement_target p width k xs) [] p cc width k xs =
       SOME (x64_erase op, n) /\
     (x64_transfer op ==> symbols (x64_target_name op) = x64_displacement_target p width k xs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_relative_cond] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:x64_cond` ASSUME_TAC)
    (ISPEC `(decode_cond:num->x64_cond option) cc` (cases "option")) THENL
   [ASM_REWRITE_TAC[distinctness "option"];
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC (SPECL [`symbols:(num list)->word64`; `name:num list`; `p:word64`;
                         `XJumpIf c`; `width:num`; `k:num`; `xs:byte8 list`;
                         `op:x64_instr`; `n:num`] X64_NUMERIC_RELATIVE) THEN
    ASM_REWRITE_TAC[x64_target_name; x64_erase]]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: Label-Free Numeric Machine Execution (`X64NumericExecution.v`)    *)
(* ------------------------------------------------------------------------- *)
let x64_numeric_step = new_definition
 `x64_numeric_step (num_decode:word64->byte8 list->(x64_instr#num) option)
                   (num_target:word64->byte8 list->word64)
                   (Q:x64_state->bool) (s:x64_state) <=>
    let p = x64_pc s in
    let window = x64_current_bytes (x64_dmem (x64_machine s)) p 15 in
    match num_decode p window with
    | NONE -> F
    | SOME (op, width) ->
        let npc = w64_offset p width in
        x64_interp_all (\l. num_target p window) npc op (x64_machine s)
          (\d'. Q (MK_x64_state d' npc))
          (\a d'. Q (MK_x64_state d' a))`;;

let x64_terminates = new_definition
 `x64_terminates (step:(x64_state->bool)->x64_state->bool) (Q:x64_state->bool) (s:x64_state) <=>
    !R. (!t. Q t ==> R t) /\ (!t. step R t ==> R t) ==> R s`;;

let x64_numeric_compatible = new_definition
 `x64_numeric_compatible (labels:(num list)->word64)
                         (decode:word64->byte8 list->(x64_instr#num) option)
                         (num_decode:word64->byte8 list->(x64_instr#num) option)
                         (num_target:word64->byte8 list->word64) <=>
    !p bytes op n.
      decode p bytes = SOME (op, n) ==>
      num_decode p bytes = SOME (x64_erase op, n) /\
      (x64_transfer op ==> labels (x64_target_name op) = num_target p bytes)`;;

let X64_NUMERIC_STEP_AS_STEP_ALL = prove
 (`!nd nt P s.
     x64_numeric_step nd nt P s <=>
     x64_step_all
       (MK_x64_exec (\l. nt (x64_pc s) (x64_current_bytes (x64_dmem (x64_machine s)) (x64_pc s) 15))
                    (x64_loaded_fetch nd (x64_dmem (x64_machine s))))
       P s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_numeric_step; x64_step_all; x64_loaded_fetch; x64_labels; x64_fetch;
              LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `p:x64_instr#num` SUBST1_TAC)
    (ISPEC `(nd:word64->byte8 list->(x64_instr#num) option) (x64_pc s)
              (x64_current_bytes (x64_dmem (x64_machine s)) (x64_pc s) 15)` (cases "option")) THENL
   [REWRITE_TAC[];
    MP_TAC (ISPEC `p:x64_instr#num` PAIR_SURJECTIVE) THEN
    DISCH_THEN (X_CHOOSE_THEN `op:x64_instr` (X_CHOOSE_THEN `w:num` SUBST1_TAC)) THEN
    REWRITE_TAC[]]);;

let X64_NUMERIC_STEP_MONO = prove
 (`!nd nt P Q.
     (!s. P s ==> Q s) ==>
     (!s. x64_numeric_step nd nt P s ==> x64_numeric_step nd nt Q s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL
    [`MK_x64_exec (\l. nt (x64_pc s) (x64_current_bytes (x64_dmem (x64_machine s)) (x64_pc s) 15))
                  (x64_loaded_fetch nd (x64_dmem (x64_machine s)))`;
     `P:x64_state->bool`; `Q:x64_state->bool`] X64_STEP_ALL_MONO) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN (MP_TAC o SPEC `s:x64_state`) THEN
    REWRITE_TAC[GSYM X64_NUMERIC_STEP_AS_STEP_ALL] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_NUMERIC_STEP_NONEMPTY = prove
 (`!nd nt P s. x64_numeric_step nd nt P s ==> ?t. P t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[X64_NUMERIC_STEP_AS_STEP_ALL] THEN
  DISCH_THEN (MATCH_ACCEPT_TAC o MATCH_MP X64_STEP_ALL_NONEMPTY));;

let X64_TERMINATES_BASE = prove
 (`!step Q s. Q s ==> x64_terminates step Q s`,
  REWRITE_TAC[x64_terminates] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  DISCH_THEN (fun h -> MATCH_MP_TAC (CONJUNCT1 h) THEN FIRST_ASSUM ACCEPT_TAC));;

let X64_TERMINATES_INDUCT = prove
 (`!step Q R.
     (!t. Q t ==> R t) /\ (!t. step R t ==> R t) ==>
     (!s. x64_terminates step Q s ==> R s)`,
  REWRITE_TAC[x64_terminates] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  DISCH_THEN (fun h -> MATCH_MP_TAC h THEN FIRST_ASSUM ACCEPT_TAC));;

let X64_TERMINATES_STEP = prove
 (`!step Q s.
     (!P1 P2. (!t. P1 t ==> P2 t) ==> (!t. step P1 t ==> step P2 t)) /\
     step (x64_terminates step Q) s ==>
     x64_terminates step Q s`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[x64_terminates] THEN GEN_TAC THEN
  DISCH_THEN (fun h ->
    MATCH_MP_TAC (CONJUNCT2 h) THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`x64_terminates step Q`; `R:x64_state->bool`]) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC X64_TERMINATES_INDUCT THEN ACCEPT_TAC h;
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]));;

let X64_NUMERIC_TERMINATES_NONEMPTY = prove
 (`!nd nt Q s. x64_terminates (x64_numeric_step nd nt) Q s ==> ?t. Q t`,
  REPEAT GEN_TAC THEN
  MP_TAC (SPECL [`x64_numeric_step nd nt`; `Q:x64_state->bool`;
                 `\u:x64_state. ?t:x64_state. Q t`] X64_TERMINATES_INDUCT) THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `t0:x64_state` THEN DISCH_TAC THEN
      EXISTS_TAC `t0:x64_state` THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `t0:x64_state` THEN
      DISCH_THEN (MP_TAC o MATCH_MP X64_NUMERIC_STEP_NONEMPTY) THEN
      DISCH_THEN (X_CHOOSE_THEN `u:x64_state` (ACCEPT_TAC o CONV_RULE BETA_CONV))];
    DISCH_THEN (MATCH_ACCEPT_TAC o SPEC `s:x64_state`)]);;

let X64_NUMERIC_STEP = prove
 (`!labels decode nd nt s P.
     x64_numeric_compatible labels decode nd nt /\
     x64_loaded_step labels decode P s ==>
     x64_numeric_step nd nt P s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_numeric_compatible; x64_loaded_step; x64_step_all;
              x64_loaded_fetch; x64_labels; x64_fetch; x64_numeric_step;
              LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `p:x64_instr#num` ASSUME_TAC)
    (ISPEC `(decode:word64->byte8 list->(x64_instr#num) option) (x64_pc s)
              (x64_current_bytes (x64_dmem (x64_machine s)) (x64_pc s) 15)` (cases "option")) THENL
   [ASM_REWRITE_TAC[];
    MP_TAC (ISPEC `p:x64_instr#num` PAIR_SURJECTIVE) THEN
    DISCH_THEN (X_CHOOSE_THEN `op:x64_instr` (X_CHOOSE_THEN `width:num` SUBST_ALL_TAC)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPECL
      [`x64_pc s`; `x64_current_bytes (x64_dmem (x64_machine s)) (x64_pc s) 15`;
       `op:x64_instr`; `width:num`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    REWRITE_TAC[] THEN
    MP_TAC (SPECL
      [`labels:(num list)->word64`;
       `(nt:word64->byte8 list->word64) (x64_pc s)
          (x64_current_bytes (x64_dmem (x64_machine s)) (x64_pc s) 15)`;
       `w64_offset (x64_pc s) width`; `op:x64_instr`; `x64_machine s`;
       `\d'. (P:x64_state->bool) (MK_x64_state d' (w64_offset (x64_pc s) width))`;
       `\a d'. (P:x64_state->bool) (MK_x64_state d' a)`]
      X64_ERASE_INTERP) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

let X64_NUMERIC_EXECUTION = prove
 (`!labels decode nd nt P Q s.
     x64_numeric_compatible labels decode nd nt /\
     (!t. P t ==> Q t) /\
     x64_loaded_ev labels decode P s ==>
     x64_terminates (x64_numeric_step nd nt) Q s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC (SPECL
    [`labels:(num list)->word64`;
     `decode:word64->byte8 list->(x64_instr#num) option`;
     `P:x64_state->bool`;
     `x64_terminates (x64_numeric_step nd nt) Q`]
    X64_LOADED_EV_INDUCT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `s0:x64_state` THEN DISCH_TAC THEN
      MATCH_MP_TAC X64_TERMINATES_BASE THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `s0:x64_state` THEN DISCH_TAC THEN
      MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
       [MATCH_ACCEPT_TAC X64_NUMERIC_STEP_MONO;
        MATCH_MP_TAC X64_NUMERIC_STEP THEN
        MAP_EVERY EXISTS_TAC
          [`labels:(num list)->word64`; `decode:word64->byte8 list->(x64_instr#num) option`] THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    DISCH_THEN (fun h -> MATCH_MP_TAC h THEN FIRST_ASSUM ACCEPT_TAC)]);;

let X64_HIDDEN_TO_NUMERIC_EXECUTION = prove
 (`!image decode exe nd nt P Q d p.
     x64_image_encoding image decode exe /\
     x64_loaded_image image (x64_dmem d) /\
     x64_numeric_compatible (x64_labels exe) decode nd nt /\
     (!x y. P x /\ x64_state_overlay image x y ==> Q y) /\
     x64_ev exe P (MK_x64_state (x64_hidden image d) p) ==>
     x64_terminates (x64_numeric_step nd nt) Q (MK_x64_state d p) /\ (?t. Q t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  SUBGOAL_THEN `x64_terminates (x64_numeric_step nd nt) Q (MK_x64_state d p)` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_NUMERIC_EXECUTION THEN
    MAP_EVERY EXISTS_TAC
      [`x64_labels exe`; `decode:word64->byte8 list->(x64_instr#num) option`; `Q:x64_state->bool`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      GEN_TAC THEN DISCH_THEN ACCEPT_TAC;
      MATCH_MP_TAC X64_LOADED_FROM_HIDDEN THEN
      MAP_EVERY EXISTS_TAC [`image:word64->byte8 option`; `P:x64_state->bool`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC X64_NUMERIC_TERMINATES_NONEMPTY THEN
      MAP_EVERY EXISTS_TAC
        [`nd:word64->byte8 list->(x64_instr#num) option`;
         `nt:word64->byte8 list->word64`;
         `MK_x64_state d p`] THEN
      FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_numeric_execution_theorems =
 [ "X64_ERASE_LOCAL", X64_ERASE_LOCAL;
   "X64_ERASE_TRANSFER", X64_ERASE_TRANSFER;
   "X64_ERASE_IDEMPOTENT", X64_ERASE_IDEMPOTENT;
   "X64_ERASE_INTERP", X64_ERASE_INTERP;
   "X64_RELATIVE_ADDRESS", X64_RELATIVE_ADDRESS;
   "X64_REBASE_ADDRESS", X64_REBASE_ADDRESS;
   "X64_REBASE_ADDRESS_W64", X64_REBASE_ADDRESS_W64;
   "X64_UNSIGNED_LE_PREFIX", X64_UNSIGNED_LE_PREFIX;
   "X64_SIGNED_LE_W64_PREFIX", X64_SIGNED_LE_W64_PREFIX;
   "X64_RELATIVE_SOUND", X64_RELATIVE_SOUND;
   "X64_RELATIVE_PREFIX", X64_RELATIVE_PREFIX;
   "X64_RELATIVE_REBASE", X64_RELATIVE_REBASE;
   "X64_NUMERIC_RELATIVE", X64_NUMERIC_RELATIVE;
   "X64_NUMERIC_CONDITION", X64_NUMERIC_CONDITION;
   "X64_NUMERIC_STEP_AS_STEP_ALL", X64_NUMERIC_STEP_AS_STEP_ALL;
   "X64_NUMERIC_STEP_MONO", X64_NUMERIC_STEP_MONO;
   "X64_NUMERIC_STEP_NONEMPTY", X64_NUMERIC_STEP_NONEMPTY;
   "X64_TERMINATES_BASE", X64_TERMINATES_BASE;
   "X64_TERMINATES_INDUCT", X64_TERMINATES_INDUCT;
   "X64_TERMINATES_STEP", X64_TERMINATES_STEP;
   "X64_NUMERIC_TERMINATES_NONEMPTY", X64_NUMERIC_TERMINATES_NONEMPTY;
   "X64_NUMERIC_STEP", X64_NUMERIC_STEP;
   "X64_NUMERIC_EXECUTION", X64_NUMERIC_EXECUTION;
   "X64_HIDDEN_TO_NUMERIC_EXECUTION", X64_HIDDEN_TO_NUMERIC_EXECUTION ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 numeric execution theorem: " ^ name);
      Printf.printf "[X64 NUMERIC EXECUTION VERIFIED] %s\n%!" name)
    x64_numeric_execution_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_numeric_execution";;
