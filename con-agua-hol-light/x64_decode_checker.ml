(* ========================================================================= *)
(* x64_decode_checker.ml: Faithful HOL Light port of `X64DecodeRM.v`,        *)
(* `X64DecodeAlu.v`, `X64DecodeChecker.v`, `X64DecodeCheckerPrefix.v`,       *)
(* `X64LocalOpcodes.v`, `X64DecodeRebase.v`, and `X64NumericDecode.v` —      *)
(* the COMPLETE concrete x86-64 scalar instruction byte decoder for ConAgua. *)
(*                                                                           *)
(* Proves:                                                                   *)
(*   - Full ModR/M, SIB, REX, displacement, ALU, Move, Stack, and relative   *)
(*     branch/call byte decoding (`x64_decode_rm`, `x64_decode_alu`,         *)
(*     `x64_decode_prefixed`, `x64_decode_at`, `x64_numeric_target`,         *)
(*     `x64_numeric_decode`)                                                 *)
(*   - Prefix stability & width bounds (`X64_DECODE_RM_PREFIX`,              *)
(*     `X64_DECODE_ALU_PREFIX`, `X64_DECODE_PREFIXED_PREFIX`,                *)
(*     `X64_DECODE_AT_PREFIX`)                                               *)
(*   - Local non-transfer classification (`X64_LOCAL_DECODE_ALU`,            *)
(*     `X64_LOCAL_DECODE_PREFIXED`, `X64_NUMERIC_LOCAL`)                     *)
(*   - PIE load-bias rebase invariance (`X64_DECODE_REBASE`)                 *)
(*   - Label-free numeric decoding compatibility (`X64_NUMERIC_DECODING`,    *)
(*     `X64_CHECKER_NUMERIC_COMPATIBLE`)                                     *)
(*   - Concrete zero-abstract-parameter capstone                             *)
(*     `X64_CONCRETE_CHECKER_NUMERIC_EXECUTION` lifting static sized x64     *)
(*     assembly directly to concrete label-free byte execution with          *)
(*     constructive poststate non-vacuity                                    *)
(*   - Concrete machine-code decoding of the actual `ca_start` instruction   *)
(*     bytes from pinned `checker.s` (`X64_DECODE_START_MOV_RAX`,            *)
(*     `X64_DECODE_START_CMP_R9_RAX`, `X64_DECODE_START_JB_SETUP`,           *)
(*     `X64_DECODE_RET`).                                                    *)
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
open X64_sized_host;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Byte-List Dropping, Prefix Bounds, and ModR/M Decoder             *)
(* (`X64DecodeRM.v`)                                                         *)
(* ------------------------------------------------------------------------- *)
let x64_drop = new_recursive_definition num_RECURSION
 `(!(xs:byte8 list). x64_drop 0 xs = xs) /\
  (!n (xs:byte8 list). x64_drop (SUC n) xs =
     match xs with
     | [] -> []
     | CONS b rest -> x64_drop n rest)`;;

let X64_DROP_LENGTH = prove
 (`!n (xs:byte8 list). LENGTH (x64_drop n xs) = LENGTH xs - n`,
  INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[x64_drop; LENGTH; SUB_0; SUB_SUC]);;

let X64_DROP_APPEND = prove
 (`!n (xs:byte8 list) (tail:byte8 list).
     n <= LENGTH xs ==> x64_drop n (APPEND xs tail) = APPEND (x64_drop n xs) tail`,
  INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[x64_drop; APPEND; LENGTH; LE; NOT_SUC; LE_SUC] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_UNSIGNED_LE_PREFIX_BOUND = prove
 (`!k bs suffix v.
     x64_unsigned_le k bs = SOME v ==>
     k <= LENGTH bs /\ x64_unsigned_le k (APPEND bs suffix) = SOME v`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[x64_unsigned_le; LE_0];
    LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[x64_unsigned_le; APPEND; LENGTH] THENL
     [REWRITE_TAC[distinctness "option"];
      DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `u:num` ASSUME_TAC)
        (ISPEC `x64_unsigned_le k t` (cases "option")) THENL
       [ASM_REWRITE_TAC[distinctness "option"];
        ASM_REWRITE_TAC[injectivity "option"; LE_SUC] THEN DISCH_TAC THEN
        FIRST_X_ASSUM (MP_TAC o SPECL [`t:byte8 list`; `suffix:byte8 list`; `u:num`]) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]]]);;

let X64_SIGNED_LE_W64_PREFIX_BOUND = prove
 (`!w bs suffix z.
     x64_signed_le_w64 w bs = SOME z ==>
     w <= LENGTH bs /\ x64_signed_le_w64 w (APPEND bs suffix) = SOME z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_signed_le_w64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `v:num` ASSUME_TAC)
    (ISPEC `x64_unsigned_le w bs` (cases "option")) THENL
   [ASM_REWRITE_TAC[distinctness "option"];
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC (SPECL [`w:num`; `bs:byte8 list`; `suffix:byte8 list`; `v:num`]
              X64_UNSIGNED_LE_PREFIX_BOUND) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let X64_SIGNED_LE_AFTER_PREFIX = prove
 (`!w used xs tail z.
     used <= LENGTH xs /\ x64_signed_le_w64 w (x64_drop used xs) = SOME z ==>
     used + w <= LENGTH xs /\ x64_signed_le_w64 w (x64_drop used (APPEND xs tail)) = SOME z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`w:num`; `x64_drop used xs`; `tail:byte8 list`; `z:word64`]
            X64_SIGNED_LE_W64_PREFIX_BOUND) THEN
  ASM_REWRITE_TAC[X64_DROP_LENGTH] THEN STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN `used + w <= used + (LENGTH (xs:byte8 list) - used)` MP_TAC THENL
     [REWRITE_TAC[LE_ADD_LCANCEL] THEN FIRST_ASSUM ACCEPT_TAC;
      ONCE_REWRITE_TAC[ADD_SYM] THEN
      SUBGOAL_THEN `(LENGTH (xs:byte8 list) - used) + used = LENGTH xs` SUBST1_TAC THENL
       [MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC;
        ONCE_REWRITE_TAC[ADD_SYM] THEN DISCH_THEN ACCEPT_TAC]];
    MP_TAC (SPECL [`used:num`; `xs:byte8 list`; `tail:byte8 list`] X64_DROP_APPEND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let x64_reg_of = new_definition
 `x64_reg_of (n:num) : reg16 option =
    if n < 16 then
      SOME (EL n [RAX;RCX;RDX;RBX;RSP;RBP;RSI;RDI;R8;R9;R10;R11;R12;R13;R14;R15])
    else NONE`;;

let x64_decode_cond = new_definition
 `x64_decode_cond (n:num) : x64_cond option =
    if n < 16 then
      SOME (EL n [CO;CNO;CB;CAE;CE;CNE;CBE;CA;CS;CNS;CP;CNP;CL;CGE;CLE;CG])
    else NONE`;;

let x64_rex_field = new_definition
 `x64_rex_field (rex:num) (bit:num) (field:num) : num =
    if (rex DIV (2 EXP bit)) MOD 2 = 1 then field + 8 else field`;;

let x64_middle_field = new_definition
 `x64_middle_field (v:num) : num = (v DIV 8) MOD 8`;;

let x64_sib_scale = new_definition
 `x64_sib_scale (sib:num) : x64_scale =
    let bits = sib DIV 64 in
    if bits = 0 then Sc1 else if bits = 1 then Sc2 else if bits = 2 then Sc4 else Sc8`;;

let x64_decode_base = new_definition
 `x64_decode_base (rex:num) (mode:num) (low:num) : reg16 option =
    if mode = 0 /\ low = 5 then NONE else x64_reg_of (x64_rex_field rex 0 low)`;;

let x64_decode_sib = new_definition
 `x64_decode_sib (rex:num) (mode:num) (b:byte8) : (reg16 # (reg16 # x64_scale) option) option =
    let sib = U8 b in
    let ix = x64_rex_field rex 1 (x64_middle_field sib) in
    match x64_decode_base rex mode (sib MOD 8) with
    | NONE -> NONE
    | SOME baseReg ->
        if ix = 4 then SOME (baseReg, NONE)
        else match x64_reg_of ix with
             | NONE -> NONE
             | SOME r -> SOME (baseReg, SOME (r, x64_sib_scale sib))`;;

let x64_decode_disp = new_definition
 `x64_decode_disp (mode:num) (r:reg16) (baseReg:reg16) (ix:(reg16#x64_scale) option)
                  (used:num) (xs:byte8 list) : (reg16 # x64_rm # num) option =
    if mode = 0 then SOME (r, XMem (MK_addr baseReg ix (W64 0)), used)
    else
      let w = if mode = 1 then 1 else 4 in
      match x64_signed_le_w64 w xs with
      | NONE -> NONE
      | SOME dx -> SOME (r, XMem (MK_addr baseReg ix dx), used + w)`;;

let x64_decode_rm = new_definition
 `x64_decode_rm (rex:num) (xs:byte8 list) : (reg16 # x64_rm # num) option =
    if rex = 0 \/ (64 <= rex /\ rex < 80) then
      match xs with
      | [] -> NONE
      | CONS b rest ->
          let mode = U8 b DIV 64 in
          let low = U8 b MOD 8 in
          match x64_reg_of (x64_rex_field rex 2 (x64_middle_field (U8 b))) with
          | NONE -> NONE
          | SOME r ->
              if mode = 3 then
                match x64_reg_of (x64_rex_field rex 0 low) with
                | NONE -> NONE
                | SOME q -> SOME (r, XReg q, 1)
              else if low = 4 then
                match rest with
                | [] -> NONE
                | CONS sib tail ->
                    match x64_decode_sib rex mode sib with
                    | NONE -> NONE
                    | SOME (baseReg, ix) -> x64_decode_disp mode r baseReg ix 2 tail
              else
                match x64_decode_base rex mode low with
                | NONE -> NONE
                | SOME baseReg -> x64_decode_disp mode r baseReg NONE 1 rest
    else NONE`;;

let X64_DECODE_DISP_PREFIX = prove
 (`!mode r baseReg ix used xs tail dst op n.
     x64_decode_disp mode r baseReg ix used xs = SOME (dst, op, n) ==>
     n <= used + LENGTH xs /\
     x64_decode_disp mode r baseReg ix used (APPEND xs tail) = SOME (dst, op, n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_decode_disp; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[LE_ADD];
    DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `dx:word64` ASSUME_TAC)
      (ISPEC `x64_signed_le_w64 (if mode = 1 then 1 else 4) xs` (cases "option")) THENL
     [ASM_REWRITE_TAC[distinctness "option"];
      ASM_REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN
      DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
      MP_TAC (SPECL [`if mode = 1 then 1 else 4`; `xs:byte8 list`; `tail:byte8 list`; `dx:word64`]
                X64_SIGNED_LE_W64_PREFIX_BOUND) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LE_ADD_LCANCEL]]]);;

let X64_DECODE_RM_PREFIX = prove
 (`!rex xs tail r op n.
     x64_decode_rm rex xs = SOME (r, op, n) ==>
     n <= LENGTH xs /\ x64_decode_rm rex (APPEND xs tail) = SOME (r, op, n)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_decode_rm; APPEND; LENGTH; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `dst:reg16` ASSUME_TAC)
    (ISPEC `x64_reg_of (x64_rex_field rex 2 (x64_middle_field (U8 h)))` (cases "option")) THENL
   [ASM_REWRITE_TAC[distinctness "option"];
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `q:reg16` ASSUME_TAC)
        (ISPEC `x64_reg_of (x64_rex_field rex 0 (U8 h MOD 8))` (cases "option")) THENL
       [ASM_REWRITE_TAC[distinctness "option"];
        ASM_REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN
        DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
        REWRITE_TAC[ONE; LE_SUC; LE_0]];
      COND_CASES_TAC THEN REWRITE_TAC[] THENL
       [DISJ_CASES_THEN2 SUBST1_TAC
          (X_CHOOSE_THEN `sib:byte8` (X_CHOOSE_THEN `rest:byte8 list` SUBST1_TAC))
          (ISPEC `t:byte8 list` (cases "list")) THEN
        REWRITE_TAC[APPEND; LENGTH; distinctness "option"] THEN
        DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `bi:reg16#(reg16#x64_scale) option` ASSUME_TAC)
          (ISPEC `x64_decode_sib rex (U8 h DIV 64) sib` (cases "option")) THENL
         [ASM_REWRITE_TAC[distinctness "option"];
          MP_TAC (ISPEC `bi:reg16#(reg16#x64_scale) option` PAIR_SURJECTIVE) THEN
          DISCH_THEN (X_CHOOSE_THEN `baseReg:reg16` (X_CHOOSE_THEN `ix:(reg16#x64_scale) option` SUBST_ALL_TAC)) THEN
          ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
          MP_TAC (SPECL [`U8 h DIV 64`; `dst:reg16`; `baseReg:reg16`; `ix:(reg16#x64_scale) option`;
                         `2`; `rest:byte8 list`; `tail:byte8 list`; `r:reg16`; `op:x64_rm`; `n:num`]
                    X64_DECODE_DISP_PREFIX) THEN
          ASM_REWRITE_TAC[TWO; ONE; ADD_CLAUSES]];
        DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `baseReg:reg16` ASSUME_TAC)
          (ISPEC `x64_decode_base rex (U8 h DIV 64) (U8 h MOD 8)` (cases "option")) THENL
         [ASM_REWRITE_TAC[distinctness "option"];
          ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
          MP_TAC (SPECL [`U8 h DIV 64`; `dst:reg16`; `baseReg:reg16`; `NONE:(reg16#x64_scale) option`;
                         `1`; `t:byte8 list`; `tail:byte8 list`; `r:reg16`; `op:x64_rm`; `n:num`]
                    X64_DECODE_DISP_PREFIX) THEN
          ASM_REWRITE_TAC[ONE; ADD_CLAUSES]]]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: ALU, Move, Stack, and Prefixed Decoders                           *)
(* (`X64DecodeAlu.v`, `X64DecodeChecker.v`, `X64LocalOpcodes.v`)             *)
(* ------------------------------------------------------------------------- *)
let x64_alu_tag_INDUCT, x64_alu_tag_RECURSION = define_type
  "x64_alu_tag = XAluBin x64_bin | XAluCmp";;

let x64_alu_emit = new_recursive_definition x64_alu_tag_RECURSION
 `(!b dst src. x64_alu_emit (XAluBin b) dst src = XBin b dst src) /\
  (!dst src. x64_alu_emit XAluCmp dst src = XCmp dst src)`;;

let X64_LOCAL_ALU_EMIT = prove
 (`!tag dst src. ~x64_transfer (x64_alu_emit tag dst src)`,
  MATCH_MP_TAC x64_alu_tag_INDUCT THEN REWRITE_TAC[x64_alu_emit; x64_transfer]);;

let x64_alu_form_INDUCT, x64_alu_form_RECURSION = define_type
  "x64_alu_form = XAluRegForm bool x64_alu_tag
                | XAluAccForm x64_alu_tag
                | XAluIMulForm num
                | XAluGroupForm num
                | XAluShiftForm (x64_cnt option)
                | XAluMulForm";;

let x64_alu_registers = new_definition
 `x64_alu_registers rex xs toReg tag : (x64_instr#num) option =
    match x64_decode_rm rex xs with
    | NONE -> NONE
    | SOME (r, other, n) ->
        let i = if toReg then x64_alu_emit tag (XReg r) (XRM other)
                else x64_alu_emit tag other (XRM (XReg r)) in
        SOME (i, n)`;;

let x64_alu_immediate = new_definition
 `x64_alu_immediate width used xs (emit:x64_opnd->x64_instr) : (x64_instr#num) option =
    match x64_signed_le_w64 width (x64_drop used xs) with
    | NONE -> NONE
    | SOME z -> SOME (emit (XImm z), used + width)`;;

let x64_alu_group_op = new_definition
 `x64_alu_group_op (field:reg16) : x64_alu_tag option =
    match field with
    | RAX -> SOME (XAluBin XAdd)
    | RCX -> SOME (XAluBin XOr)
    | RSP -> SOME (XAluBin XAnd)
    | RBP -> SOME (XAluBin XSub)
    | RDI -> SOME XAluCmp
    | _ -> NONE`;;

let x64_alu_group = new_definition
 `x64_alu_group rex width xs : (x64_instr#num) option =
    match x64_decode_rm rex xs with
    | NONE -> NONE
    | SOME (field, dst, n) ->
        match x64_alu_group_op field with
        | NONE -> NONE
        | SOME tag -> x64_alu_immediate width n xs (x64_alu_emit tag dst)`;;

let x64_alu_imul = new_definition
 `x64_alu_imul rex width xs : (x64_instr#num) option =
    match x64_decode_rm rex xs with
    | SOME (dst, XReg src, n) ->
        if src = dst then x64_alu_immediate width n xs (XIMul dst) else NONE
    | _ -> NONE`;;

let x64_alu_shift_op = new_definition
 `x64_alu_shift_op (field:reg16) : x64_shift option =
    match field with
    | RSP -> SOME XShl
    | RBP -> SOME XShr
    | RDI -> SOME XSar
    | _ -> NONE`;;

let x64_alu_shift = new_definition
 `x64_alu_shift rex (amount:x64_cnt option) xs : (x64_instr#num) option =
    match x64_decode_rm rex xs with
    | NONE -> NONE
    | SOME (field, dst, n) ->
        match x64_alu_shift_op field with
        | NONE -> NONE
        | SOME sh ->
            match amount with
            | NONE ->
                (match x64_drop n xs with
                 | [] -> NONE
                 | CONS b rest -> SOME (XShift sh dst (XCImm (U8 b)), SUC n))
            | SOME c -> SOME (XShift sh dst c, n)`;;

let x64_alu_opcode = new_definition
 `x64_alu_opcode (opc:num) : x64_alu_form option =
    if opc = 1 then SOME (XAluRegForm F (XAluBin XAdd))
    else if opc = 3 then SOME (XAluRegForm T (XAluBin XAdd))
    else if opc = 5 then SOME (XAluAccForm (XAluBin XAdd))
    else if opc = 9 then SOME (XAluRegForm F (XAluBin XOr))
    else if opc = 11 then SOME (XAluRegForm T (XAluBin XOr))
    else if opc = 33 then SOME (XAluRegForm F (XAluBin XAnd))
    else if opc = 35 then SOME (XAluRegForm T (XAluBin XAnd))
    else if opc = 37 then SOME (XAluAccForm (XAluBin XAnd))
    else if opc = 41 then SOME (XAluRegForm F (XAluBin XSub))
    else if opc = 43 then SOME (XAluRegForm T (XAluBin XSub))
    else if opc = 49 then SOME (XAluRegForm F (XAluBin XXor))
    else if opc = 51 then SOME (XAluRegForm T (XAluBin XXor))
    else if opc = 57 then SOME (XAluRegForm F XAluCmp)
    else if opc = 59 then SOME (XAluRegForm T XAluCmp)
    else if opc = 61 then SOME (XAluAccForm XAluCmp)
    else if opc = 105 then SOME (XAluIMulForm 4)
    else if opc = 107 then SOME (XAluIMulForm 1)
    else if opc = 129 then SOME (XAluGroupForm 4)
    else if opc = 131 then SOME (XAluGroupForm 1)
    else if opc = 193 then SOME (XAluShiftForm NONE)
    else if opc = 209 then SOME (XAluShiftForm (SOME (XCImm 1)))
    else if opc = 211 then SOME (XAluShiftForm (SOME XCLow))
    else if opc = 247 then SOME XAluMulForm
    else NONE`;;

let x64_decode_alu = new_definition
 `x64_decode_alu rex opc xs : (x64_instr#num) option =
    if 72 <= rex /\ rex <= 79 then
      match x64_alu_opcode opc with
      | NONE -> NONE
      | SOME form ->
          match form with
          | XAluRegForm dir tag -> x64_alu_registers rex xs dir tag
          | XAluAccForm tag -> x64_alu_immediate 4 0 xs (x64_alu_emit tag (XReg RAX))
          | XAluIMulForm w -> x64_alu_imul rex w xs
          | XAluGroupForm w -> x64_alu_group rex w xs
          | XAluShiftForm amt -> x64_alu_shift rex amt xs
          | XAluMulForm ->
              match x64_decode_rm rex xs with
              | SOME (RSP, src, n) -> SOME (XMul src, n)
              | _ -> NONE
    else NONE`;;

let x64_widen = new_definition
 `x64_widen (extra:num) (r:(x64_instr#num) option) : (x64_instr#num) option =
    match r with
    | NONE -> NONE
    | SOME (op, n) -> SOME (op, extra + n)`;;

let x64_decode_move = new_definition
 `x64_decode_move rex opc xs : (x64_instr#num) option =
    match x64_decode_rm rex xs with
    | NONE -> NONE
    | SOME (r, d, n) ->
        if opc = 137 then
          SOME ((if 72 <= rex then XMov64 d (XRM (XReg r)) else XMov32 d (XReg r)), n)
        else if opc = 139 then
          SOME ((if 72 <= rex then XMov64 (XReg r) (XRM d) else XMov32 (XReg r) d), n)
        else if opc = 141 then
          (match d with XMem a -> SOME (XLea r a, n) | XReg _ -> NONE)
        else if opc = 199 then
          (if r = RAX then x64_alu_immediate 4 n xs (XMov64 d) else NONE)
        else NONE`;;

let x64_decode_wide_escape = new_definition
 `x64_decode_wide_escape rex (xs:byte8 list) : (x64_instr#num) option =
    match xs with
    | [] -> NONE
    | CONS x tail ->
        match x64_decode_rm rex tail with
        | NONE -> NONE
        | SOME (r, d, n) ->
            let sz = SUC n in
            let op = U8 x in
            if op = 175 then SOME (XIMul r (XRM d), sz)
            else if op = 182 then
              (match d with XMem a -> SOME (XMovZX8 r a, sz) | XReg _ -> NONE)
            else if 64 <= op then
              (match x64_decode_cond (op - 64) with
               | NONE -> NONE
               | SOME cc -> SOME (XCmov cc r d, sz))
            else NONE`;;

let x64_decode_wide = new_definition
 `x64_decode_wide rex opc xs : (x64_instr#num) option =
    if opc = 15 then x64_decode_wide_escape rex xs
    else if opc = 137 \/ opc = 139 \/ opc = 141 \/ opc = 199 then x64_decode_move rex opc xs
    else if 184 <= opc /\ opc <= 191 then
      (match x64_reg_of ((opc - 184) + 8 * (rex MOD 2)) with
       | NONE -> NONE
       | SOME r ->
           match x64_signed_le_w64 8 xs with
           | NONE -> NONE
           | SOME z -> SOME (XMov64 (XReg r) (XImm z), 8))
    else x64_decode_alu rex opc xs`;;

let x64_decode_stack = new_definition
 `x64_decode_stack rex opc : (x64_instr#num) option =
    if 80 <= opc /\ opc <= 95 then
      match x64_reg_of ((opc MOD 8) + 8 * (rex MOD 2)) with
      | NONE -> NONE
      | SOME r -> SOME ((if opc < 88 then XPush (XRM (XReg r)) else XPop (XReg r)), 0)
    else NONE`;;

let x64_decode_prefixed = new_definition
 `x64_decode_prefixed rex opc xs : (x64_instr#num) option =
    if 72 <= rex then x64_decode_wide rex opc xs
    else if opc = 137 \/ opc = 139 then x64_decode_move rex opc xs
    else x64_decode_stack rex opc`;;

let x64_decode_at = new_definition
 `x64_decode_at (symbols:(num list)->word64) (name:num list) (p:word64) (bs:byte8 list)
                : (x64_instr#num) option =
    match bs with
    | [] -> NONE
    | CONS b xs ->
        let op = U8 b in
        if op = 195 then SOME (XRet, 1)
        else if op = 232 then x64_relative symbols name p XCall 5 4 xs
        else if op = 233 then x64_relative symbols name p XJump 5 4 xs
        else if op = 235 then x64_relative symbols name p XJump 2 1 xs
        else if op = 15 then
          (match xs with
           | [] -> NONE
           | CONS c tail ->
               if 128 <= U8 c then
                 x64_relative_cond x64_decode_cond symbols name p (U8 c - 128) 6 4 tail
               else NONE)
        else if 64 <= op /\ op < 80 then
          (match xs with
           | [] -> NONE
           | CONS c tail -> x64_widen 2 (x64_decode_prefixed op (U8 c) tail))
        else if 112 <= op /\ op < 128 then
          x64_relative_cond x64_decode_cond symbols name p (op - 112) 2 1 xs
        else x64_widen 1 (x64_decode_prefixed 0 op xs)`;;

let x64_numeric_target = new_definition
 `x64_numeric_target (p:word64) (bs:byte8 list) : word64 =
    match bs with
    | [] -> W64 0
    | CONS b xs ->
        let op = U8 b in
        if op = 195 then W64 0
        else if op = 232 \/ op = 233 then x64_displacement_target p 5 4 xs
        else if op = 235 then x64_displacement_target p 2 1 xs
        else if op = 15 then
          (match xs with
           | [] -> W64 0
           | CONS c tail -> x64_displacement_target p 6 4 tail)
        else if 64 <= op /\ op < 80 then W64 0
        else if 112 <= op /\ op < 128 then x64_displacement_target p 2 1 xs
        else W64 0`;;

let x64_numeric_decode = new_definition
 `x64_numeric_decode (p:word64) (bs:byte8 list) : (x64_instr#num) option =
    x64_decode_at (\s. x64_numeric_target p bs) [] p bs`;;

(* ------------------------------------------------------------------------- *)
(* Part 3: Local Non-Transfer Classification (`X64LocalOpcodes.v`)           *)
(* ------------------------------------------------------------------------- *)
let X64_LOCAL_ALU_IMMEDIATE = prove
 (`!w used xs emit op n.
     (!src. ~x64_transfer (emit src)) /\
     x64_alu_immediate w used xs emit = SOME (op, n) ==>
     ~x64_transfer op`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_alu_immediate] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `z:word64` SUBST1_TAC)
    (ISPEC `x64_signed_le_w64 w (x64_drop used xs)` (cases "option")) THENL
   [REWRITE_TAC[distinctness "option"];
    REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
    ASM_REWRITE_TAC[]]);;

let X64_LOCAL_DECODE_ALU = prove
 (`!rex opc xs op n. x64_decode_alu rex opc xs = SOME (op, n) ==> ~x64_transfer op`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_decode_alu] THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `form:x64_alu_form` SUBST1_TAC)
    (ISPEC `x64_alu_opcode opc` (cases "option")) THEN
  REWRITE_TAC[distinctness "option"] THEN
  SPEC_TAC (`form:x64_alu_form`, `form:x64_alu_form`) THEN
  MATCH_MP_TAC x64_alu_form_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[] THENL
   [(* XAluRegForm *)
    REWRITE_TAC[x64_alu_registers; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `p:reg16#x64_rm#num` SUBST1_TAC)
      (ISPEC `x64_decode_rm rex xs` (cases "option")) THEN
    REWRITE_TAC[distinctness "option"] THEN
    MP_TAC (ISPEC `p:reg16#x64_rm#num` PAIR_SURJECTIVE) THEN
    DISCH_THEN (X_CHOOSE_THEN `r:reg16` (X_CHOOSE_THEN `qn:x64_rm#num` SUBST1_TAC)) THEN
    MP_TAC (ISPEC `qn:x64_rm#num` PAIR_SURJECTIVE) THEN
    DISCH_THEN (X_CHOOSE_THEN `other:x64_rm` (X_CHOOSE_THEN `m:num` SUBST1_TAC)) THEN
    REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
    COND_CASES_TAC THEN REWRITE_TAC[X64_LOCAL_ALU_EMIT];
    (* XAluAccForm *)
    DISCH_TAC THEN MATCH_MP_TAC X64_LOCAL_ALU_IMMEDIATE THEN
    MAP_EVERY EXISTS_TAC [`4`; `0`; `xs:byte8 list`; `x64_alu_emit a (XReg RAX)`; `n:num`] THEN
    ASM_REWRITE_TAC[X64_LOCAL_ALU_EMIT];
    (* XAluIMulForm *)
    REWRITE_TAC[x64_alu_imul] THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `p:reg16#x64_rm#num` SUBST1_TAC)
      (ISPEC `x64_decode_rm rex xs` (cases "option")) THEN
    REWRITE_TAC[distinctness "option"] THEN
    MP_TAC (ISPEC `p:reg16#x64_rm#num` PAIR_SURJECTIVE) THEN
    DISCH_THEN (X_CHOOSE_THEN `dst:reg16` (X_CHOOSE_THEN `qn:x64_rm#num` SUBST1_TAC)) THEN
    MP_TAC (ISPEC `qn:x64_rm#num` PAIR_SURJECTIVE) THEN
    DISCH_THEN (X_CHOOSE_THEN `src:x64_rm` (X_CHOOSE_THEN `m:num` SUBST1_TAC)) THEN
    SPEC_TAC (`src:x64_rm`, `src:x64_rm`) THEN MATCH_MP_TAC x64_rm_INDUCT THEN
    CONJ_TAC THEN GEN_TAC THEN REWRITE_TAC[distinctness "option"] THEN
    COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"] THEN DISCH_TAC THEN
    MATCH_MP_TAC X64_LOCAL_ALU_IMMEDIATE THEN
    MAP_EVERY EXISTS_TAC [`a:num`; `m:num`; `xs:byte8 list`; `XIMul dst`; `n:num`] THEN
    ASM_REWRITE_TAC[x64_transfer];
    (* XAluGroupForm *)
    REWRITE_TAC[x64_alu_group] THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `p:reg16#x64_rm#num` SUBST1_TAC)
      (ISPEC `x64_decode_rm rex xs` (cases "option")) THEN
    REWRITE_TAC[distinctness "option"] THEN
    MP_TAC (ISPEC `p:reg16#x64_rm#num` PAIR_SURJECTIVE) THEN
    DISCH_THEN (X_CHOOSE_THEN `field:reg16` (X_CHOOSE_THEN `qn:x64_rm#num` SUBST1_TAC)) THEN
    MP_TAC (ISPEC `qn:x64_rm#num` PAIR_SURJECTIVE) THEN
    DISCH_THEN (X_CHOOSE_THEN `dst:x64_rm` (X_CHOOSE_THEN `m:num` SUBST1_TAC)) THEN
    REWRITE_TAC[] THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `tag:x64_alu_tag` SUBST1_TAC)
      (ISPEC `x64_alu_group_op field` (cases "option")) THEN
    REWRITE_TAC[distinctness "option"] THEN DISCH_TAC THEN
    MATCH_MP_TAC X64_LOCAL_ALU_IMMEDIATE THEN
    MAP_EVERY EXISTS_TAC [`a:num`; `m:num`; `xs:byte8 list`; `x64_alu_emit tag dst`; `n:num`] THEN
    ASM_REWRITE_TAC[X64_LOCAL_ALU_EMIT];
    (* XAluShiftForm *)
    REWRITE_TAC[x64_alu_shift] THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `p:reg16#x64_rm#num` SUBST1_TAC)
      (ISPEC `x64_decode_rm rex xs` (cases "option")) THEN
    REWRITE_TAC[distinctness "option"] THEN
    MP_TAC (ISPEC `p:reg16#x64_rm#num` PAIR_SURJECTIVE) THEN
    DISCH_THEN (X_CHOOSE_THEN `field:reg16` (X_CHOOSE_THEN `qn:x64_rm#num` SUBST1_TAC)) THEN
    MP_TAC (ISPEC `qn:x64_rm#num` PAIR_SURJECTIVE) THEN
    DISCH_THEN (X_CHOOSE_THEN `dst:x64_rm` (X_CHOOSE_THEN `m:num` SUBST1_TAC)) THEN
    REWRITE_TAC[] THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `sh:x64_shift` SUBST1_TAC)
      (ISPEC `x64_alu_shift_op field` (cases "option")) THEN
    REWRITE_TAC[distinctness "option"] THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `c:x64_cnt` SUBST1_TAC)
      (ISPEC `a:x64_cnt option` (cases "option")) THENL
     [DISJ_CASES_THEN2 SUBST1_TAC
        (X_CHOOSE_THEN `b:byte8` (X_CHOOSE_THEN `rest:byte8 list` SUBST1_TAC))
        (ISPEC `x64_drop m xs` (cases "list")) THEN
      REWRITE_TAC[distinctness "option"; injectivity "option"; PAIR_EQ] THEN
      DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
      REWRITE_TAC[x64_transfer];
      REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN
      DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
      REWRITE_TAC[x64_transfer]];
    (* XAluMulForm *)
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `p:reg16#x64_rm#num` SUBST1_TAC)
      (ISPEC `x64_decode_rm rex xs` (cases "option")) THEN
    REWRITE_TAC[distinctness "option"] THEN
    MP_TAC (ISPEC `p:reg16#x64_rm#num` PAIR_SURJECTIVE) THEN
    DISCH_THEN (X_CHOOSE_THEN `field:reg16` (X_CHOOSE_THEN `qn:x64_rm#num` SUBST1_TAC)) THEN
    MP_TAC (ISPEC `qn:x64_rm#num` PAIR_SURJECTIVE) THEN
    DISCH_THEN (X_CHOOSE_THEN `src:x64_rm` (X_CHOOSE_THEN `m:num` SUBST1_TAC)) THEN
    SPEC_TAC (`field:reg16`, `field:reg16`) THEN MATCH_MP_TAC reg16_INDUCT THEN
    REWRITE_TAC[distinctness "option"; injectivity "option"; PAIR_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
    REWRITE_TAC[x64_transfer]]);;

let X64_LOCAL_DECODE_MOVE = prove
 (`!rex opc xs op n. x64_decode_move rex opc xs = SOME (op, n) ==> ~x64_transfer op`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_decode_move] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `p:reg16#x64_rm#num` SUBST1_TAC)
    (ISPEC `x64_decode_rm rex xs` (cases "option")) THEN
  REWRITE_TAC[distinctness "option"] THEN
  MP_TAC (ISPEC `p:reg16#x64_rm#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN (X_CHOOSE_THEN `r:reg16` (X_CHOOSE_THEN `dn:x64_rm#num` SUBST1_TAC)) THEN
  MP_TAC (ISPEC `dn:x64_rm#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN (X_CHOOSE_THEN `d:x64_rm` (X_CHOOSE_THEN `m:num` SUBST1_TAC)) THEN
  REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
    COND_CASES_TAC THEN REWRITE_TAC[x64_transfer];
    COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN
      DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
      COND_CASES_TAC THEN REWRITE_TAC[x64_transfer];
      COND_CASES_TAC THEN REWRITE_TAC[] THENL
       [SPEC_TAC (`d:x64_rm`, `d:x64_rm`) THEN MATCH_MP_TAC x64_rm_INDUCT THEN
        CONJ_TAC THEN GEN_TAC THEN REWRITE_TAC[distinctness "option"; injectivity "option"; PAIR_EQ] THEN
        DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
        REWRITE_TAC[x64_transfer];
        COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"] THEN
        COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"] THEN
        DISCH_TAC THEN MATCH_MP_TAC X64_LOCAL_ALU_IMMEDIATE THEN
        MAP_EVERY EXISTS_TAC [`4`; `m:num`; `xs:byte8 list`; `XMov64 d`; `n:num`] THEN
        ASM_REWRITE_TAC[x64_transfer]]]]);;

let X64_LOCAL_DECODE_WIDE_ESCAPE = prove
 (`!rex xs op n. x64_decode_wide_escape rex xs = SOME (op, n) ==> ~x64_transfer op`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_decode_wide_escape; distinctness "option"] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `p:reg16#x64_rm#num` SUBST1_TAC)
    (ISPEC `x64_decode_rm rex t` (cases "option")) THEN
  REWRITE_TAC[distinctness "option"] THEN
  MP_TAC (ISPEC `p:reg16#x64_rm#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN (X_CHOOSE_THEN `r:reg16` (X_CHOOSE_THEN `dn:x64_rm#num` SUBST1_TAC)) THEN
  MP_TAC (ISPEC `dn:x64_rm#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN (X_CHOOSE_THEN `d:x64_rm` (X_CHOOSE_THEN `m:num` SUBST1_TAC)) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
    REWRITE_TAC[x64_transfer];
    COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [SPEC_TAC (`d:x64_rm`, `d:x64_rm`) THEN MATCH_MP_TAC x64_rm_INDUCT THEN
      CONJ_TAC THEN GEN_TAC THEN REWRITE_TAC[distinctness "option"; injectivity "option"; PAIR_EQ] THEN
      DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
      REWRITE_TAC[x64_transfer];
      COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"] THEN
      DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `cc:x64_cond` SUBST1_TAC)
        (ISPEC `x64_decode_cond (U8 h - 64)` (cases "option")) THEN
      REWRITE_TAC[distinctness "option"; injectivity "option"; PAIR_EQ] THEN
      DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
      REWRITE_TAC[x64_transfer]]]);;

let X64_LOCAL_DECODE_PREFIXED = prove
 (`!rex opc xs op n. x64_decode_prefixed rex opc xs = SOME (op, n) ==> ~x64_transfer op`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_decode_prefixed; x64_decode_wide; x64_decode_stack] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [MATCH_ACCEPT_TAC X64_LOCAL_DECODE_WIDE_ESCAPE;
      COND_CASES_TAC THEN REWRITE_TAC[] THENL
       [MATCH_ACCEPT_TAC X64_LOCAL_DECODE_MOVE;
        COND_CASES_TAC THEN REWRITE_TAC[] THENL
         [DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `r:reg16` SUBST1_TAC)
            (ISPEC `x64_reg_of (opc - 184 + 8 * rex MOD 2)` (cases "option")) THEN
          REWRITE_TAC[distinctness "option"] THEN
          DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `z:word64` SUBST1_TAC)
            (ISPEC `x64_signed_le_w64 8 xs` (cases "option")) THEN
          REWRITE_TAC[distinctness "option"; injectivity "option"; PAIR_EQ] THEN
          DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
          REWRITE_TAC[x64_transfer];
          MATCH_ACCEPT_TAC X64_LOCAL_DECODE_ALU]]];
    COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [MATCH_ACCEPT_TAC X64_LOCAL_DECODE_MOVE;
      COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"] THEN
      DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `r:reg16` SUBST1_TAC)
        (ISPEC `x64_reg_of (opc MOD 8 + 8 * rex MOD 2)` (cases "option")) THEN
      REWRITE_TAC[distinctness "option"; injectivity "option"; PAIR_EQ] THEN
      DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
      COND_CASES_TAC THEN REWRITE_TAC[x64_transfer]]]);;

let X64_NUMERIC_LOCAL = prove
 (`!symbols extra rex opc xs op n.
     x64_widen extra (x64_decode_prefixed rex opc xs) = SOME (op, n) ==>
     x64_widen extra (x64_decode_prefixed rex opc xs) = SOME (x64_erase op, n) /\
     (x64_transfer op ==> symbols (x64_target_name op) = W64 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_widen] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `p:x64_instr#num` ASSUME_TAC)
    (ISPEC `x64_decode_prefixed rex opc xs` (cases "option")) THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN
  MP_TAC (ISPEC `p:x64_instr#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN (X_CHOOSE_THEN `i:x64_instr` (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
  SUBGOAL_THEN `~x64_transfer i` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_LOCAL_DECODE_PREFIXED THEN
    MAP_EVERY EXISTS_TAC [`rex:num`; `opc:num`; `xs:byte8 list`; `m:num`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN `x64_erase i = i` ASSUME_TAC THENL
     [MATCH_MP_TAC (REWRITE_RULE[] X64_ERASE_LOCAL) THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: PIE Load-Bias Rebase (`X64DecodeRebase.v`) and Label-Free Numeric *)
(* Decoding (`X64NumericDecode.v`) + Concrete Capstone                       *)
(* ------------------------------------------------------------------------- *)
let X64_RELATIVE_COND_REBASE = prove
 (`!a b name x bias cc w dw bytes op n.
     x64_relative_cond x64_decode_cond a name (W64 x) cc w dw bytes = SOME (op, n) /\
     (x64_transfer op ==> b name = W64 (U64 (a name) + bias)) ==>
     x64_relative_cond x64_decode_cond b name (W64 (x + bias)) cc w dw bytes = SOME (op, n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_relative_cond] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `c:x64_cond` SUBST1_TAC)
    (ISPEC `x64_decode_cond cc` (cases "option")) THEN
  REWRITE_TAC[distinctness "option"] THEN STRIP_TAC THEN
  MATCH_MP_TAC (SPECL [`a:(num list)->word64`; `b:(num list)->word64`; `name:num list`;
                       `x:num`; `bias:num`; `XJumpIf c`; `w:num`; `dw:num`;
                       `bytes:byte8 list`; `op:x64_instr`; `n:num`] X64_RELATIVE_REBASE) THEN
  ASM_REWRITE_TAC[x64_transfer]);;

let X64_DECODE_REBASE = prove
 (`!a b name x bias bs op n.
     x64_decode_at a name (W64 x) bs = SOME (op, n) /\
     (x64_transfer op ==> b name = W64 (U64 (a name) + bias)) ==>
     x64_decode_at b name (W64 (x + bias)) bs = SOME (op, n)`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `byte0:byte8` (X_CHOOSE_THEN `xs:byte8 list` SUBST1_TAC))
    (ISPEC `bs:byte8 list` (cases "list")) THEN
  REWRITE_TAC[x64_decode_at; distinctness "option"; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [STRIP_TAC THEN
    MATCH_MP_TAC (SPECL [`a:(num list)->word64`; `b:(num list)->word64`; `name:num list`;
                         `x:num`; `bias:num`; `XCall`; `5`; `4`;
                         `xs:byte8 list`; `op:x64_instr`; `n:num`] X64_RELATIVE_REBASE) THEN
    ASM_REWRITE_TAC[x64_transfer]; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [STRIP_TAC THEN
    MATCH_MP_TAC (SPECL [`a:(num list)->word64`; `b:(num list)->word64`; `name:num list`;
                         `x:num`; `bias:num`; `XJump`; `5`; `4`;
                         `xs:byte8 list`; `op:x64_instr`; `n:num`] X64_RELATIVE_REBASE) THEN
    ASM_REWRITE_TAC[x64_transfer]; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [STRIP_TAC THEN
    MATCH_MP_TAC (SPECL [`a:(num list)->word64`; `b:(num list)->word64`; `name:num list`;
                         `x:num`; `bias:num`; `XJump`; `2`; `1`;
                         `xs:byte8 list`; `op:x64_instr`; `n:num`] X64_RELATIVE_REBASE) THEN
    ASM_REWRITE_TAC[x64_transfer]; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [DISJ_CASES_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `c:byte8` (X_CHOOSE_THEN `tail:byte8 list` SUBST1_TAC))
      (ISPEC `xs:byte8 list` (cases "list")) THEN
    REWRITE_TAC[distinctness "option"] THEN
    COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"] THEN
    MATCH_ACCEPT_TAC X64_RELATIVE_COND_REBASE; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [MATCH_ACCEPT_TAC X64_RELATIVE_COND_REBASE;
    STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_NUMERIC_DECODING = prove
 (`!symbols name p bs op n.
     x64_decode_at symbols name p bs = SOME (op, n) ==>
     x64_numeric_decode p bs = SOME (x64_erase op, n) /\
     (x64_transfer op ==> symbols (x64_target_name op) = x64_numeric_target p bs)`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `byte0:byte8` (X_CHOOSE_THEN `xs:byte8 list` SUBST1_TAC))
    (ISPEC `bs:byte8 list` (cases "list")) THEN
  REWRITE_TAC[x64_numeric_decode; x64_numeric_target; x64_decode_at;
              distinctness "option"; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[x64_erase; x64_transfer]; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN
    MATCH_MP_TAC (SPECL [`symbols:(num list)->word64`; `name:num list`; `p:word64`;
                         `XCall`; `5`; `4`; `xs:byte8 list`; `op:x64_instr`; `n:num`]
                    X64_NUMERIC_RELATIVE) THEN
    ASM_REWRITE_TAC[x64_target_name; x64_erase]; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN
    MATCH_MP_TAC (SPECL [`symbols:(num list)->word64`; `name:num list`; `p:word64`;
                         `XJump`; `5`; `4`; `xs:byte8 list`; `op:x64_instr`; `n:num`]
                    X64_NUMERIC_RELATIVE) THEN
    ASM_REWRITE_TAC[x64_target_name; x64_erase]; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN
    MATCH_MP_TAC (SPECL [`symbols:(num list)->word64`; `name:num list`; `p:word64`;
                         `XJump`; `2`; `1`; `xs:byte8 list`; `op:x64_instr`; `n:num`]
                    X64_NUMERIC_RELATIVE) THEN
    ASM_REWRITE_TAC[x64_target_name; x64_erase]; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [DISJ_CASES_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `c:byte8` (X_CHOOSE_THEN `tail:byte8 list` SUBST1_TAC))
      (ISPEC `xs:byte8 list` (cases "list")) THEN
    ASM_REWRITE_TAC[distinctness "option"] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"] THEN
    MATCH_ACCEPT_TAC X64_NUMERIC_CONDITION; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [DISJ_CASES_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `c:byte8` (X_CHOOSE_THEN `tail:byte8 list` SUBST1_TAC))
      (ISPEC `xs:byte8 list` (cases "list")) THEN
    ASM_REWRITE_TAC[distinctness "option"] THEN
    MATCH_ACCEPT_TAC X64_NUMERIC_LOCAL; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_ACCEPT_TAC X64_NUMERIC_CONDITION;
    MATCH_ACCEPT_TAC X64_NUMERIC_LOCAL]);;

(* Unconditional numeric compatibility for ANY executable *)
let X64_CHECKER_NUMERIC_COMPATIBLE = prove
 (`!exe.
     x64_numeric_compatible (x64_labels exe)
       (x64_checker_decode x64_decode_at exe)
       x64_numeric_decode x64_numeric_target`,
  GEN_TAC THEN REWRITE_TAC[x64_numeric_compatible; x64_checker_decode] THEN
  REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_NUMERIC_DECODING);;

(* Concrete zero-abstract-decoder end-to-end capstone *)
let X64_CONCRETE_CHECKER_NUMERIC_EXECUTION = prove
 (`!start xs image P Q d p.
     x64_sized_layout start xs /\
     x64_decoded_rows x64_decode_at (x64_sized_labels start xs) image start xs /\
     x64_loaded_image image (x64_dmem d) /\
     (!x y. P x /\ x64_state_overlay image x y ==> Q y) /\
     x64_ev (x64_sized_exec start xs) P (MK_x64_state (x64_hidden image d) p) ==>
     x64_terminates (x64_numeric_step x64_numeric_decode x64_numeric_target) Q (MK_x64_state d p) /\
     (?t. Q t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC X64_SIZED_PROGRAM_TO_NUMERIC_EXECUTION THEN
  MAP_EVERY EXISTS_TAC
    [`x64_decode_at`; `start:num`; `xs:(x64_dir#num) list`;
     `image:word64->byte8 option`; `P:x64_state->bool`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  MP_TAC (SPEC `x64_sized_exec start xs` X64_CHECKER_NUMERIC_COMPATIBLE) THEN
  SUBGOAL_THEN `x64_labels (x64_sized_exec start xs) = x64_sized_labels start xs` SUBST1_TAC THENL
   [REWRITE_TAC[x64_sized_exec; x64_labels]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: Concrete Machine-Code Decoding Proofs on Actual `checker.s` Bytes *)
(* (`X64DecodeChecker.decode_start_a`, `decode_start_compare`,               *)
(*  `decode_start_setup`)                                                    *)
(* ------------------------------------------------------------------------- *)
let rec el_num_conv tm =
  match tm with
  | Comb(Comb(Const("EL", _), n), _) when is_numeral n ->
      let k = dest_small_numeral n in
      if k = 0 then (REWR_CONV (CONJUNCT1 EL) THENC REWR_CONV HD) tm
      else (RATOR_CONV (RAND_CONV num_CONV) THENC REWR_CONV (CONJUNCT2 EL) THENC
            RAND_CONV (REWR_CONV TL) THENC el_num_conv) tm
  | _ -> failwith "el_num_conv";;

let rec unsigned_le_conv tm =
  match tm with
  | Comb(Comb(Const("x64_unsigned_le", _), n), _) when is_numeral n ->
      let k = dest_small_numeral n in
      if k = 0 then REWR_CONV (CONJUNCT1 x64_unsigned_le) tm
      else (RATOR_CONV (RAND_CONV num_CONV) THENC REWR_CONV (CONJUNCT2 x64_unsigned_le) THENC
            REWRITE_CONV[U8_B8; BYTE8_MOD] THENC
            ONCE_DEPTH_CONV unsigned_le_conv THENC
            NUM_REDUCE_CONV THENC
            REWRITE_CONV[] THENC
            NUM_REDUCE_CONV) tm
  | _ -> failwith "unsigned_le_conv";;

let step_eval ths =
  REWRITE_TAC (ths @ [U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF]) THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[];;

let decode_eval_tac =
  REWRITE_TAC[MAP; APPEND] THEN
  step_eval [x64_decode_at] THEN
  step_eval [x64_decode_prefixed; x64_decode_wide; x64_relative_cond] THEN
  step_eval [x64_decode_alu; x64_alu_opcode] THEN
  step_eval [x64_alu_registers; x64_alu_emit; x64_decode_rm; x64_rex_field;
             x64_middle_field; x64_reg_of; x64_decode_cond] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN
  REWRITE_TAC[] THEN
  step_eval [x64_relative] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THEN
  step_eval [x64_widen];;

let X64_DECODE_RET = prove
 (`!symbols name p tail.
     x64_decode_at symbols name p (CONS (B8 195) tail) = SOME (XRet, 1)`,
  REPEAT GEN_TAC THEN decode_eval_tac);;

let X64_DECODE_START_MOV_RAX = prove
 (`!symbols name p tail.
     x64_decode_at symbols name p (APPEND (MAP B8 [72;184;0;0;0;0;176;5;0;0]) tail) =
       SOME (XMov64 (XReg RAX) (XImm (W64 6253472382976)), 10)`,
  REPEAT GEN_TAC THEN decode_eval_tac);;

let X64_DECODE_START_CMP_R9_RAX = prove
 (`!symbols name p tail.
     x64_decode_at symbols name p (APPEND (MAP B8 [73;57;193]) tail) =
       SOME (XCmp (XReg R9) (XRM (XReg RAX)), 3)`,
  REPEAT GEN_TAC THEN decode_eval_tac);;

let X64_DECODE_START_JB_SETUP = prove
 (`!symbols name p tail.
     w64_add (w64_offset p 6) (W64 175003) = symbols name ==>
     x64_decode_at symbols name p (APPEND (MAP B8 [15;130;155;171;2;0]) tail) =
       SOME (XJumpIf CB name, 6)`,
  REPEAT STRIP_TAC THEN decode_eval_tac THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_decode_checker_theorems =
 [ "X64_DROP_LENGTH", X64_DROP_LENGTH;
   "X64_DROP_APPEND", X64_DROP_APPEND;
   "X64_UNSIGNED_LE_PREFIX_BOUND", X64_UNSIGNED_LE_PREFIX_BOUND;
   "X64_SIGNED_LE_W64_PREFIX_BOUND", X64_SIGNED_LE_W64_PREFIX_BOUND;
   "X64_SIGNED_LE_AFTER_PREFIX", X64_SIGNED_LE_AFTER_PREFIX;
   "X64_DECODE_DISP_PREFIX", X64_DECODE_DISP_PREFIX;
   "X64_DECODE_RM_PREFIX", X64_DECODE_RM_PREFIX;
   "X64_LOCAL_ALU_EMIT", X64_LOCAL_ALU_EMIT;
   "X64_LOCAL_ALU_IMMEDIATE", X64_LOCAL_ALU_IMMEDIATE;
   "X64_LOCAL_DECODE_ALU", X64_LOCAL_DECODE_ALU;
   "X64_LOCAL_DECODE_MOVE", X64_LOCAL_DECODE_MOVE;
   "X64_LOCAL_DECODE_WIDE_ESCAPE", X64_LOCAL_DECODE_WIDE_ESCAPE;
   "X64_LOCAL_DECODE_PREFIXED", X64_LOCAL_DECODE_PREFIXED;
   "X64_NUMERIC_LOCAL", X64_NUMERIC_LOCAL;
   "X64_RELATIVE_COND_REBASE", X64_RELATIVE_COND_REBASE;
   "X64_DECODE_REBASE", X64_DECODE_REBASE;
   "X64_NUMERIC_DECODING", X64_NUMERIC_DECODING;
   "X64_CHECKER_NUMERIC_COMPATIBLE", X64_CHECKER_NUMERIC_COMPATIBLE;
   "X64_CONCRETE_CHECKER_NUMERIC_EXECUTION", X64_CONCRETE_CHECKER_NUMERIC_EXECUTION;
   "X64_DECODE_RET", X64_DECODE_RET;
   "X64_DECODE_START_MOV_RAX", X64_DECODE_START_MOV_RAX;
   "X64_DECODE_START_CMP_R9_RAX", X64_DECODE_START_CMP_R9_RAX;
   "X64_DECODE_START_JB_SETUP", X64_DECODE_START_JB_SETUP ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 decode checker theorem: " ^ name);
      Printf.printf "[X64 DECODE CHECKER VERIFIED] %s\n%!" name)
    x64_decode_checker_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_decode_checker";;
