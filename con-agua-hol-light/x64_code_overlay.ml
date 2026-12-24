(* ========================================================================= *)
(* x64_code_overlay.ml: Faithful HOL Light port of:                          *)
(*   1. `X64CodeOverlay.v`: hiding loaded code bytes from logical data       *)
(*      memory (`x64_overlay`, `x64_mask`, `x64_hidden`, `x64_data_overlay`, *)
(*      `x64_state_overlay`, `x64_loaded_image`), plus full preservation     *)
(*      across multi-byte loads, byte writes, multi-byte stores, registers,  *)
(*      and flags (`X64_HIDDEN_OVERLAY`, `X64_OVERLAY_LOADED`,               *)
(*      `X64_OVERLAY_EXTENDS`, `X64_OVERLAY_LOAD`, `X64_OVERLAY_PUT`,        *)
(*      `X64_PUT_KEEPS_READABLE`, `X64_OVERLAY_STORE`, `X64_OVERLAY_REG`,    *)
(*      `X64_OVERLAY_FLAGS`).                                                *)
(*   2. `X64TextImage.v` & `X64TextRebase.v`: exact loaded code text image   *)
(*      (`x64_offset`, `x64_bytes_at`, `x64_text_image`), completeness &     *)
(*      retention (`X64_TEXT_IMAGE_CELL`, `X64_TEXT_LOADED`,                 *)
(*      `X64_TEXT_COMPLETE`, `X64_TEXT_RETAINED`), and PIE byte-by-byte      *)
(*      relocation (`X64_BIASED_OFFSET`, `X64_TEXT_REBASE`).                 *)
(*   3. `X64AbiOverlay.v`: ABI footprint separation (`x64_code_outside`,     *)
(*      `x64_abi_address`, `x64_abi_image_apart`, `x64_text_apart`),         *)
(*      disjointness bridges (`X64_TEXT_APART_IMP_ABI_APART`,                *)
(*      `X64_ABI_IMAGE_OUTSIDE`, `X64_ABI_IMAGE_APART_INTRO`), and ABI       *)
(*      memory observation preservation under hiding & overlay               *)
(*      (`X64_ABI_HIDDEN_PRESERVES`, `X64_ABI_OVERLAY_PRESERVES`).           *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats, zero MESON.                                          *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open X64_elf_mapping;;
open Agua_checker_abi_result;;
open X64_elf_sparse;;

(* ------------------------------------------------------------------------- *)
(* Part 1: `X64CodeOverlay.v` — Code Overlay over Logical/Physical Memory    *)
(* ------------------------------------------------------------------------- *)
let x64_overlay = new_definition
 `x64_overlay (image:word64->byte8 option)
              (logical:word64->byte8 option)
              (physical:word64->byte8 option) <=>
    !q. match image q with
        | SOME b -> logical q = NONE /\ physical q = SOME b
        | NONE -> logical q = physical q`;;

let x64_mask = new_definition
 `x64_mask (image:word64->byte8 option) (physical:word64->byte8 option) (q:word64) =
    match image q with
    | SOME b -> NONE
    | NONE -> physical q`;;

let x64_hidden = new_definition
 `x64_hidden (image:word64->byte8 option) (d:x64_data) =
    x64_set_mem d (x64_mask image (x64_dmem d))`;;

let x64_data_overlay = new_definition
 `x64_data_overlay image (s:x64_data) (t:x64_data) <=>
    x64_regs s = x64_regs t /\
    x64_stat s = x64_stat t /\
    x64_overlay image (x64_dmem s) (x64_dmem t)`;;

let x64_state_overlay = new_definition
 `x64_state_overlay image (s:x64_state) (t:x64_state) <=>
    x64_pc s = x64_pc t /\
    x64_data_overlay image (x64_machine s) (x64_machine t)`;;

let x64_loaded_image = new_definition
 `x64_loaded_image (image:word64->byte8 option) (physical:word64->byte8 option) <=>
    !q b. image q = SOME b ==> physical q = SOME b`;;

let X64_HIDDEN_OVERLAY = prove
 (`!image d. x64_loaded_image image (x64_dmem d) ==>
             x64_data_overlay image (x64_hidden image d) d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_loaded_image; x64_data_overlay; x64_hidden; x64_set_mem;
              x64_regs; x64_stat; x64_dmem; x64_overlay; x64_mask] THEN
  REPEAT STRIP_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:byte8` ASSUME_TAC)
    (ISPEC `(image:word64->byte8 option) q` (cases "option")) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_OVERLAY_LOADED = prove
 (`!image m n. x64_overlay image m n ==> x64_loaded_image image n`,
  REWRITE_TAC[x64_overlay; x64_loaded_image] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `q:word64`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_OVERLAY_EXTENDS = prove
 (`!image m n a b. x64_overlay image m n /\ m a = SOME b ==> n a = SOME b`,
  REWRITE_TAC[x64_overlay] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `a:word64`) THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:byte8` ASSUME_TAC)
    (ISPEC `(image:word64->byte8 option) a` (cases "option")) THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN
  DISCH_THEN (ACCEPT_TAC o SYM));;

let X64_OVERLAY_LOAD = prove
 (`!n image m m' a x.
     x64_overlay image m m' /\ x64_load n m a = SOME x ==>
     x64_load n m' a = SOME x`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[x64_load] THENL
   [STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    STRIP_TAC THEN
    DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:byte8` ASSUME_TAC)
      (ISPEC `(m:word64->byte8 option) a` (cases "option")) THENL
     [UNDISCH_TAC `(match m a, x64_load n m (w64_add a (W64 1)) with
                     SOME b,SOME v -> SOME (U8 b + 256 * v) | _ -> NONE) = SOME x` THEN
      ASM_REWRITE_TAC[distinctness "option"]; ALL_TAC] THEN
    DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `v:num` ASSUME_TAC)
      (ISPEC `x64_load n m (w64_add a (W64 1))` (cases "option")) THENL
     [UNDISCH_TAC `(match m a, x64_load n m (w64_add a (W64 1)) with
                     SOME b,SOME v -> SOME (U8 b + 256 * v) | _ -> NONE) = SOME x` THEN
      ASM_REWRITE_TAC[distinctness "option"]; ALL_TAC] THEN
    SUBGOAL_THEN `(m':word64->byte8 option) a = SOME b` ASSUME_TAC THENL
     [MATCH_MP_TAC X64_OVERLAY_EXTENDS THEN
      MAP_EVERY EXISTS_TAC [`image:word64->byte8 option`; `m:word64->byte8 option`] THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `x64_load n m' (w64_add a (W64 1)) = SOME v` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`image:word64->byte8 option`; `m:word64->byte8 option`] THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC `(match m a, x64_load n m (w64_add a (W64 1)) with
                   SOME b,SOME v -> SOME (U8 b + 256 * v) | _ -> NONE) = SOME x` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]);;

let X64_OVERLAY_PUT = prove
 (`!image m m' a old b.
     x64_overlay image m m' /\ m a = SOME old ==>
     x64_overlay image (put_byte m a b) (put_byte m' a b)`,
  REWRITE_TAC[x64_overlay] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `q:word64 = a` THENL
   [POP_ASSUM SUBST1_TAC THEN
    POP_ASSUM (fun hma -> POP_ASSUM (MP_TAC o SPEC `a:word64`) THEN ASSUME_TAC hma) THEN
    DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:byte8` ASSUME_TAC)
      (ISPEC `(image:word64->byte8 option) a` (cases "option")) THEN
    ASM_REWRITE_TAC[put_byte; distinctness "option"];
    ASM_REWRITE_TAC[put_byte] THEN
    POP_ASSUM (K ALL_TAC) THEN POP_ASSUM (K ALL_TAC) THEN
    FIRST_X_ASSUM (ACCEPT_TAC o SPEC `q:word64`)]);;

let X64_PUT_KEEPS_READABLE = prove
 (`!n m a p b x.
     x64_load n m a = SOME x ==>
     ?y. x64_load n (put_byte m p b) a = SOME y`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[x64_load] THENL
   [DISCH_TAC THEN EXISTS_TAC `0` THEN REFL_TAC;
    DISCH_TAC THEN
    DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:byte8` ASSUME_TAC)
      (ISPEC `(m:word64->byte8 option) a` (cases "option")) THENL
     [POP_ASSUM (fun h -> POP_ASSUM (MP_TAC o REWRITE_RULE[h])) THEN
      REWRITE_TAC[distinctness "option"]; ALL_TAC] THEN
    DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `v:num` ASSUME_TAC)
      (ISPEC `x64_load n m (w64_add a (W64 1))` (cases "option")) THENL
     [POP_ASSUM (fun h -> POP_ASSUM (fun hc -> POP_ASSUM (MP_TAC o REWRITE_RULE[h; hc]))) THEN
      REWRITE_TAC[distinctness "option"]; ALL_TAC] THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`m:word64->byte8 option`; `w64_add a (W64 1)`;
                                   `p:word64`; `b:byte8`; `v:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN (X_CHOOSE_THEN `y:num` ASSUME_TAC) THEN
    REWRITE_TAC[put_byte] THEN COND_CASES_TAC THENL
     [EXISTS_TAC `U8 b + 256 * y` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `U8 c + 256 * y` THEN ASM_REWRITE_TAC[]]]);;

let X64_OVERLAY_STORE = prove
 (`!n image m m' a old v.
     x64_overlay image m m' /\ x64_load n m a = SOME old ==>
     x64_overlay image (x64_store n m a v) (x64_store n m' a v)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[x64_store; x64_load] THENL
   [STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    STRIP_TAC THEN
    DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:byte8` ASSUME_TAC)
      (ISPEC `(m:word64->byte8 option) a` (cases "option")) THENL
     [POP_ASSUM (fun h -> POP_ASSUM (MP_TAC o REWRITE_RULE[h])) THEN
      REWRITE_TAC[distinctness "option"]; ALL_TAC] THEN
    DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `rest:num` ASSUME_TAC)
      (ISPEC `x64_load n m (w64_add a (W64 1))` (cases "option")) THENL
     [POP_ASSUM (fun h -> POP_ASSUM (fun hb -> POP_ASSUM (MP_TAC o REWRITE_RULE[h; hb]))) THEN
      REWRITE_TAC[distinctness "option"]; ALL_TAC] THEN
    MP_TAC (SPECL [`n:num`; `m:word64->byte8 option`; `w64_add a (W64 1)`;
                   `a:word64`; `B8 v`; `rest:num`] X64_PUT_KEEPS_READABLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN (X_CHOOSE_THEN `tail:num` ASSUME_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `tail:num` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC X64_OVERLAY_PUT THEN EXISTS_TAC `b:byte8` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_OVERLAY_REG = prove
 (`!image s t r v.
     x64_data_overlay image s t ==>
     x64_data_overlay image (x64_set_reg s r v) (x64_set_reg t r v)`,
  REWRITE_TAC[x64_data_overlay; x64_set_reg; x64_regs; x64_stat; x64_dmem] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let X64_OVERLAY_FLAGS = prove
 (`!image s t f.
     x64_data_overlay image s t ==>
     x64_data_overlay image (x64_set_flags s f) (x64_set_flags t f)`,
  REWRITE_TAC[x64_data_overlay; x64_set_flags; x64_regs; x64_stat; x64_dmem] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: `X64TextImage.v` & `X64TextRebase.v` — Text Image & Relocation    *)
(* ------------------------------------------------------------------------- *)
let ELF_NTH_EL = prove
 (`!(bs:byte8 list) i. i < LENGTH bs ==> elf_nth bs i = SOME (EL i bs)`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `k:num` SUBST1_TAC)
    (SPEC `i:num` num_CASES) THENL
   [REWRITE_TAC[elf_nth; EL; HD];
    REWRITE_TAC[LT_SUC; elf_nth; NOT_SUC; SUC_SUB1; EL; TL] THEN
    FIRST_ASSUM MATCH_ACCEPT_TAC]);;

let ELF_NTH_SOME_IFF = prove
 (`!(bs:byte8 list) i v. elf_nth bs i = SOME v <=> i < LENGTH bs /\ EL i bs = v`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `i < LENGTH (bs:byte8 list)` ASSUME_TAC THENL
     [MATCH_MP_TAC ELF_NTH_SOME_LT THEN EXISTS_TAC `v:byte8` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC (SPECL [`bs:byte8 list`; `i:num`] ELF_NTH_EL) THEN
    ASM_REWRITE_TAC[injectivity "option"] THEN DISCH_THEN (ACCEPT_TAC o SYM);
    STRIP_TAC THEN
    MP_TAC (SPECL [`bs:byte8 list`; `i:num`] ELF_NTH_EL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]);;

let x64_text_image = new_definition
 `x64_text_image (start:num) (bs:byte8 list) (p:word64) =
    if U64 p < start then NONE else elf_nth bs (U64 p - start)`;;

let X64_TEXT_IMAGE_CELL = prove
 (`!start bs p v.
     x64_text_image start bs p = SOME v ==>
     ?i. elf_nth bs i = SOME v /\ U64 p = start + i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_text_image] THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"] THEN
  DISCH_TAC THEN EXISTS_TAC `U64 p - start` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `start <= U64 p` ASSUME_TAC THENL
   [UNDISCH_TAC `~(U64 p < start)` THEN REWRITE_TAC[NOT_LT] THEN DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_W64_OFFSET_W64 = prove
 (`!a b. w64_offset (W64 a) b = W64 (a + b)`,
  REWRITE_TAC[w64_offset; U64_W64; W64_ADD_MOD_L]);;

let X64_TEXT_LOADED = prove
 (`!start bs m.
     x64_bytes_at m (W64 start) bs ==>
     x64_loaded_image (x64_text_image start bs) m`,
  REWRITE_TAC[X64_BYTES_AT_INDEX; x64_loaded_image] THEN REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`start:num`; `bs:byte8 list`; `q:word64`; `b:byte8`] X64_TEXT_IMAGE_CELL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `elf_nth (bs:byte8 list) i = SOME b` THEN
  REWRITE_TAC[ELF_NTH_SOME_IFF] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[X64_W64_OFFSET_W64] THEN
  SUBGOAL_THEN `W64 (start + i) = q` SUBST1_TAC THENL
   [SUBGOAL_THEN `start + i = U64 q` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC; MATCH_ACCEPT_TAC W64_U64];
    DISCH_THEN ACCEPT_TAC]);;

let X64_TEXT_COMPLETE = prove
 (`!start bs.
     start + LENGTH bs < WORD64_MOD ==>
     x64_bytes_at (x64_text_image start bs) (W64 start) bs`,
  REWRITE_TAC[X64_BYTES_AT_INDEX; x64_text_image; X64_W64_OFFSET_W64] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `start + i < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `start + LENGTH (bs:byte8 list)` THEN
    ASM_REWRITE_TAC[LT_ADD_LCANCEL]; ALL_TAC] THEN
  SUBGOAL_THEN `U64 (W64 (start + i)) = start + i` SUBST1_TAC THENL
   [REWRITE_TAC[U64_W64] THEN MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(start + i < start)` (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[NOT_LT; LE_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN `(start + i) - start = i` SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[ADD_SUB];
    MATCH_MP_TAC ELF_NTH_EL THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_TEXT_RETAINED = prove
 (`!start bs m.
     start + LENGTH bs < WORD64_MOD /\
     x64_loaded_image (x64_text_image start bs) m ==>
     x64_bytes_at m (W64 start) bs`,
  REWRITE_TAC[x64_loaded_image; X64_BYTES_AT_INDEX] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC (SPECL [`start:num`; `bs:byte8 list`] X64_TEXT_COMPLETE) THEN
  ASM_REWRITE_TAC[X64_BYTES_AT_INDEX] THEN
  DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_BIASED_OFFSET = prove
 (`!p bias i.
     w64_offset (W64 (p + bias)) i = W64 (U64 (w64_offset (W64 p) i) + bias)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[X64_W64_OFFSET_W64; U64_W64; W64_ADD_MOD_L] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN
  MATCH_ACCEPT_TAC ADD_SYM);;

let X64_TEXT_REBASE = prove
 (`!start bias bs p row.
     (start + bias) + LENGTH bs < WORD64_MOD /\
     x64_bytes_at (x64_text_image start bs) (W64 p) row ==>
     x64_bytes_at (x64_text_image (start + bias) bs) (W64 (p + bias)) row`,
  REWRITE_TAC[X64_BYTES_AT_INDEX] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x64_text_image start bs (w64_offset (W64 p) i) = SOME (EL i row)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC (SPECL [`start:num`; `bs:byte8 list`; `w64_offset (W64 p) i`; `EL i (row:byte8 list)`]
            X64_TEXT_IMAGE_CELL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `elf_nth (bs:byte8 list) j = SOME (EL i (row:byte8 list))` THEN
  REWRITE_TAC[ELF_NTH_SOME_IFF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `w64_offset (W64 p) i = w64_offset (W64 start) j` ASSUME_TAC THENL
   [REWRITE_TAC[X64_W64_OFFSET_W64] THEN
    SUBGOAL_THEN `start + j = U64 (w64_offset (W64 p) i)` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[X64_W64_OFFSET_W64; W64_U64]]; ALL_TAC] THEN
  SUBGOAL_THEN `w64_offset (W64 (p + bias)) i = w64_offset (W64 (start + bias)) j` SUBST1_TAC THENL
   [REWRITE_TAC[X64_BIASED_OFFSET] THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `EL i (row:byte8 list) = EL j (bs:byte8 list)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC (SPECL [`start + bias`; `bs:byte8 list`] X64_TEXT_COMPLETE) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[X64_BYTES_AT_INDEX] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: `X64AbiOverlay.v` — ABI Footprint Separation & Observation        *)
(* ------------------------------------------------------------------------- *)
let x64_code_outside = new_definition
 `x64_code_outside base size sp (q:word64) <=>
    !x. ((base <= x /\ x < base + size) \/ (sp - 24 <= x /\ x < sp + 8)) ==>
        ~(q = W64 x)`;;

let x64_abi_address = new_definition
 `x64_abi_address base size ip ni pp np sp x <=>
    ((base <= x /\ x < base + size) \/ (sp - 24 <= x /\ x < sp + 8)) \/
    (ip <= x /\ x < ip + ni) \/
    (pp <= x /\ x < pp + np)`;;

let x64_abi_image_apart = new_definition
 `x64_abi_image_apart (image:word64->byte8 option) base size ip ni pp np sp <=>
    !x. x64_abi_address base size ip ni pp np sp x ==> image (W64 x) = NONE`;;

let x64_text_apart = new_definition
 `x64_text_apart start count base size ip ni pp np sp <=>
    !x. x64_abi_address base size ip ni pp np sp x ==>
        U64 (W64 x) < start \/ start + count <= U64 (W64 x)`;;

let X64_TEXT_APART_IMP_ABI_APART = prove
 (`!start bs base size ip ni pp np sp.
     x64_text_apart start (LENGTH bs) base size ip ni pp np sp ==>
     x64_abi_image_apart (x64_text_image start bs) base size ip ni pp np sp`,
  REWRITE_TAC[x64_text_apart; x64_abi_image_apart; x64_text_image] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[];
    COND_CASES_TAC THEN REWRITE_TAC[ELF_NTH_NONE_IFF] THEN
    SUBGOAL_THEN `start <= U64 (W64 x)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(U64 (W64 x) < start)` THEN REWRITE_TAC[NOT_LT] THEN DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `start + LENGTH (bs:byte8 list) <= start + (U64 (W64 x) - start)` MP_TAC THENL
     [SUBGOAL_THEN `start + (U64 (W64 x) - start) = U64 (W64 x)` SUBST1_TAC THENL
       [ONCE_REWRITE_TAC[ADD_SYM] THEN MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[LE_ADD_LCANCEL] THEN DISCH_THEN ACCEPT_TAC]]);;

let X64_ABI_IMAGE_OUTSIDE = prove
 (`!image base size ip ni pp np sp q v.
     x64_abi_image_apart image base size ip ni pp np sp /\ image q = SOME v ==>
     x64_code_outside base size sp q`,
  REWRITE_TAC[x64_abi_image_apart; x64_code_outside] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(image:word64->byte8 option) (W64 x) = NONE`
    (fun hnone -> UNDISCH_TAC `(image:word64->byte8 option) q = SOME v` THEN
                  ASM_REWRITE_TAC[hnone; distinctness "option"]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[x64_abi_address] THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_ABI_IMAGE_APART_INTRO = prove
 (`!image base size ip ni pp np sp.
     (!q v. image q = SOME v ==> x64_code_outside base size sp q) /\
     (!i. i < ni ==> image (W64 (ip + i)) = NONE) /\
     (!i. i < np ==> image (W64 (pp + i)) = NONE) ==>
     x64_abi_image_apart image base size ip ni pp np sp`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_abi_image_apart; x64_abi_address; x64_code_outside] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  GEN_TAC THEN
  DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC
               (DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC)) THENL
   [DISJ_CASES_THEN2 ACCEPT_TAC (X_CHOOSE_THEN `v:byte8` ASSUME_TAC)
      (ISPEC `(image:word64->byte8 option) (W64 x)` (cases "option")) THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`W64 x`; `v:byte8`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN (MP_TAC o SPEC `x:num`) THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `x = ip + (x - ip)` SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[ADD_SYM] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN `ip + (x - ip) < ip + ni` MP_TAC THENL
       [SUBGOAL_THEN `ip + (x - ip) = x` SUBST1_TAC THENL
         [ONCE_REWRITE_TAC[ADD_SYM] THEN MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        REWRITE_TAC[LT_ADD_LCANCEL] THEN DISCH_THEN ACCEPT_TAC]];
    SUBGOAL_THEN `x = pp + (x - pp)` SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[ADD_SYM] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN `pp + (x - pp) < pp + np` MP_TAC THENL
       [SUBGOAL_THEN `pp + (x - pp) = x` SUBST1_TAC THENL
         [ONCE_REWRITE_TAC[ADD_SYM] THEN MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        REWRITE_TAC[LT_ADD_LCANCEL] THEN DISCH_THEN ACCEPT_TAC]]]);;

let X64_ABI_HIDDEN_PRESERVES = prove
 (`!image base size ip ni pp np sp d x.
     x64_abi_image_apart image base size ip ni pp np sp /\
     x64_abi_address base size ip ni pp np sp x ==>
     x64_dmem (x64_hidden image d) (W64 x) = x64_dmem d (W64 x)`,
  REWRITE_TAC[x64_abi_image_apart; x64_hidden; x64_set_mem; x64_dmem; x64_mask] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(image:word64->byte8 option) (W64 x) = NONE` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]]);;

let X64_ABI_OVERLAY_PRESERVES = prove
 (`!image base size ip ni pp np sp s d x.
     x64_abi_image_apart image base size ip ni pp np sp /\
     x64_data_overlay image s d /\
     x64_abi_address base size ip ni pp np sp x ==>
     x64_dmem s (W64 x) = x64_dmem d (W64 x)`,
  REWRITE_TAC[x64_abi_image_apart; x64_data_overlay; x64_overlay] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(image:word64->byte8 option) (W64 x) = NONE` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `W64 x`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_code_overlay_theorems =
 [ "X64_HIDDEN_OVERLAY", X64_HIDDEN_OVERLAY;
   "X64_OVERLAY_LOADED", X64_OVERLAY_LOADED;
   "X64_OVERLAY_EXTENDS", X64_OVERLAY_EXTENDS;
   "X64_OVERLAY_LOAD", X64_OVERLAY_LOAD;
   "X64_OVERLAY_PUT", X64_OVERLAY_PUT;
   "X64_PUT_KEEPS_READABLE", X64_PUT_KEEPS_READABLE;
   "X64_OVERLAY_STORE", X64_OVERLAY_STORE;
   "X64_OVERLAY_REG", X64_OVERLAY_REG;
   "X64_OVERLAY_FLAGS", X64_OVERLAY_FLAGS;
   "ELF_NTH_EL", ELF_NTH_EL;
   "ELF_NTH_SOME_IFF", ELF_NTH_SOME_IFF;
   "X64_TEXT_IMAGE_CELL", X64_TEXT_IMAGE_CELL;
   "X64_W64_OFFSET_W64", X64_W64_OFFSET_W64;
   "X64_TEXT_LOADED", X64_TEXT_LOADED;
   "X64_TEXT_COMPLETE", X64_TEXT_COMPLETE;
   "X64_TEXT_RETAINED", X64_TEXT_RETAINED;
   "X64_BIASED_OFFSET", X64_BIASED_OFFSET;
   "X64_TEXT_REBASE", X64_TEXT_REBASE;
   "X64_TEXT_APART_IMP_ABI_APART", X64_TEXT_APART_IMP_ABI_APART;
   "X64_ABI_IMAGE_OUTSIDE", X64_ABI_IMAGE_OUTSIDE;
   "X64_ABI_IMAGE_APART_INTRO", X64_ABI_IMAGE_APART_INTRO;
   "X64_ABI_HIDDEN_PRESERVES", X64_ABI_HIDDEN_PRESERVES;
   "X64_ABI_OVERLAY_PRESERVES", X64_ABI_OVERLAY_PRESERVES ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 code overlay theorem: " ^ name);
      Printf.printf "[X64 CODE OVERLAY VERIFIED] %s\n%!" name)
    x64_code_overlay_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_code_overlay";;
