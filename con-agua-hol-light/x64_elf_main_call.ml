(* ========================================================================= *)
(* x64_elf_main_call.ml: Faithful HOL Light port of `X64ELFMainCall.v`,      *)
(* `AguaLBufferCall.v`, and the concrete 4 MiB / 4 GiB / 64 TiB witness      *)
(* layout of `AguaLELFChecker.v` over genuine fixed-width `word64`/`byte8`   *)
(* and concrete label-free `x64_numeric_step`.                               *)
(*                                                                           *)
(* Proves (16 zero-MESON theorems):                                          *)
(*   - Part 1 (`X64ELFMainCall.v`): concrete 5-byte `CALL ca_start` bytes    *)
(*     (`e8 8d af 02 00` = `CALL +176013`), displacement decoding            *)
(*     (`X64_MAIN_DISP_READ`), return-address offset (`X64_MAIN_RETURN_OFFSET*)
(*     `), target calculation (`X64_MAIN_CALL_TARGET`), numeric instruction  *)
(*     decoding (`X64_MAIN_CALL_DECODE`), single concrete numeric CALL step  *)
(*     (`X64_MAIN_CALL_STEP`), ELF PT_LOAD read-only & executable mappings   *)
(*     (`ELF_READ_ONLY_MAPPING`, `ELF_EXECUTABLE_MAPPING`), and pinned       *)
(*     35-slot relocation preservation of embedded 1,441,908-byte `pins.bin` *)
(*     (`X64_ELF_EMBEDDED_PINS`) and main's `CALL ca_start`                  *)
(*     (`X64_ELF_EMBEDDED_CALL`).                                            *)
(*   - Part 2 (`AguaLBufferCall.v` & `AguaLELFChecker.v`): physical memory   *)
(*     buffer placement (`AGUA_BUFFER_BYTE`, `AGUA_BUFFER_OUTSIDE`,          *)
(*     `AGUA_BLANK_BYTE`), concrete 4 MiB / 4 GiB / 64 TiB witness layout    *)
(*     separation (`AGUA_WITNESS_LAYOUT_SEPARATED`), stack-store text        *)
(*     preservation (`X64_CALL_STATE_TEXT_LOADED`), and end-to-end capstone  *)
(*     starting from `main`'s `CALL ca_start` byte sequence into the checker *)
(*     (`X64_PINNED_ELF_MAIN_CALL_NUMERIC_EXECUTION`).                       *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats, zero MESON.                                          *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open X64_elf_mapping;;
open X64_elf_call;;
open X64_caller_verdict;;
open X64_trampoline_exit;;
open X64_call_hoare;;
open Agua_checker_abi_result;;
open X64_elf_sparse;;
open X64_code_overlay;;
open X64_loaded_execution;;
open X64_numeric_execution;;
open X64_sized_host;;
open X64_decode_checker;;
open X64_elf_checker_exec;;
open X64_elf_relocations;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Concrete `CALL ca_start` (`X64ELFMainCall.v`)                     *)
(* ------------------------------------------------------------------------- *)
let x64_main_disp = new_definition
 `x64_main_disp : byte8 list = MAP B8 [141; 175; 2; 0]`;;

let x64_main_call = new_definition
 `x64_main_call : byte8 list = CONS (B8 232) x64_main_disp`;;

let x64_call_pc = new_definition
 `x64_call_pc (bias:num) = W64 (1499044 + bias)`;;

let x64_return_pc = new_definition
 `x64_return_pc (bias:num) = W64 (1499049 + bias)`;;

let x64_start_pc = new_definition
 `x64_start_pc (bias:num) = W64 (1675062 + bias)`;;

let X64_MAIN_DISP_READ = prove
 (`!tail. x64_signed_le_w64 4 (APPEND x64_main_disp tail) = SOME (W64 176013)`,
  GEN_TAC THEN
  REWRITE_TAC[x64_main_disp; MAP; APPEND; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let X64_MAIN_RETURN_OFFSET = prove
 (`!bias. w64_offset (x64_call_pc bias) 5 = x64_return_pc bias`,
  GEN_TAC THEN REWRITE_TAC[x64_call_pc; x64_return_pc; X64_W64_OFFSET_W64] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `(1499044 + bias) + 5 = (1499044 + 5) + bias` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC ADD_SYM;
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_MAIN_CALL_TARGET = prove
 (`!bias tail.
     x64_numeric_target (x64_call_pc bias) (APPEND x64_main_call tail) = x64_start_pc bias`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_main_call; APPEND; x64_numeric_target; U8_B8; BYTE8_MOD;
              LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; X64_MAIN_DISP_READ; x64_call_pc; x64_start_pc;
              X64_RELATIVE_ADDRESS; U64_W64; WORD64_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `(1499044 + bias) + 176018 = (1499044 + 176018) + bias` SUBST1_TAC THENL
   [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_MAIN_CALL_DECODE = prove
 (`!bias tail.
     x64_numeric_decode (x64_call_pc bias) (APPEND x64_main_call tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_main_call; APPEND; x64_numeric_decode; x64_decode_at; U8_B8; BYTE8_MOD;
              LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_relative; X64_MAIN_DISP_READ] THEN
  SUBGOAL_THEN
    `x64_numeric_target (x64_call_pc bias) (CONS (B8 232) (APPEND x64_main_disp tail)) =
     x64_start_pc bias` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM APPEND; GSYM x64_main_call; X64_MAIN_CALL_TARGET];
    ALL_TAC] THEN
  SUBGOAL_THEN `w64_add (w64_offset (x64_call_pc bias) 5) (W64 176013) = x64_start_pc bias`
    SUBST1_TAC THENL
   [REWRITE_TAC[x64_call_pc; x64_start_pc; X64_RELATIVE_ADDRESS; U64_W64; WORD64_MOD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `(1499044 + bias) + 176018 = (1499044 + 176018) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    REWRITE_TAC[]]);;

let X64_MAIN_CALL_STEP = prove
 (`!bias d old P.
     x64_bytes_at (x64_dmem d) (x64_call_pc bias) x64_main_call /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME old /\
     P (MK_x64_state (x64_call_state d (x64_return_pc bias)) (x64_start_pc bias)) ==>
     x64_numeric_step x64_numeric_decode x64_numeric_target P
       (MK_x64_state d (x64_call_pc bias))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?rest. x64_current_bytes (x64_dmem d) (x64_call_pc bias) 15 =
                       APPEND x64_main_call rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_main_call; x64_main_disp; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_MAIN_CALL_DECODE; X64_MAIN_CALL_TARGET; X64_MAIN_RETURN_OFFSET;
                  x64_interp_all; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[x64_write_mem_all; x64_set_reg; x64_dmem; GSYM x64_call_sp] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  MP_TAC (ASSUME `(P:x64_state->bool) (MK_x64_state (x64_call_state d (x64_return_pc bias)) (x64_start_pc bias))`) THEN
  REWRITE_TAC[x64_call_state; x64_set_mem; x64_set_reg; x64_regs; x64_stat; x64_dmem]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: ELF PT_LOAD Read-Only & Executable Mappings + Pinned Slices       *)
(* (`X64ELFMainCall.read_only_mapping`, `executable_mapping`,                *)
(*  `embedded_pins`, `embedded_call`)                                        *)
(* ------------------------------------------------------------------------- *)
let ELF_READ_ONLY_MAPPING = prove
 (`!f va old.
     va < 1493968 ==>
     elf_map_byte elf_checker_loads f va old = SOME (elf_octet f va)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[elf_checker_loads; elf_map_byte; elf_inside;
              seg_vaddr; seg_foff; seg_memsz; seg_filesz; LE_0; ADD_CLAUSES; SUB_0] THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[]);;

let ELF_EXECUTABLE_MAPPING = prove
 (`!f va old.
     1498064 <= va /\ va < 2633648 ==>
     elf_map_byte elf_checker_loads f va old = SOME (elf_octet f (va - 4096))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[elf_checker_loads; elf_map_byte; elf_inside;
              seg_vaddr; seg_foff; seg_memsz; seg_filesz] THEN
  SUBGOAL_THEN `~(0 <= va /\ va < 0 + 1493968)` (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[DE_MORGAN_THM; NOT_LT] THEN DISJ2_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `1498064` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `1498064 <= va /\ va < 1498064 + 1135584` (fun h -> REWRITE_TAC[h]) THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `1498064 + 1135584 = 2633648` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  CONV_TAC (LAND_CONV let_CONV) THEN
  MP_TAC (REWRITE_RULE[LE_EXISTS] (ASSUME `1498064 <= va`)) THEN
  DISCH_THEN (X_CHOOSE_THEN `d:num` (fun hd ->
    SUBGOAL_THEN `va - 1498064 = d` SUBST1_TAC THENL
     [REWRITE_TAC[hd; ADD_SUB2]; ALL_TAC] THEN
    SUBGOAL_THEN `va - 4096 = 1493968 + d` SUBST1_TAC THENL
     [REWRITE_TAC[hd] THEN
      SUBGOAL_THEN `1498064 + d = 4096 + (1493968 + d)` SUBST1_TAC THENL
       [REWRITE_TAC[ADD_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[ADD_SUB2]];
      ALL_TAC] THEN
    SUBGOAL_THEN `d < 1135584` (fun hlt -> REWRITE_TAC[hlt]) THEN
    MP_TAC (REWRITE_RULE[hd] (ASSUME `va < 2633648`)) THEN
    SUBGOAL_THEN `2633648 = 1498064 + 1135584` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[LT_ADD_LCANCEL]])));;

let X64_ELF_EMBEDDED_PINS = prove
 (`!f pins bias value old.
     elf_file_at f 12400 pins /\
     LENGTH pins = 1441908 /\
     2642696 + bias < WORD64_MOD ==>
     x64_bytes_at (elf_install_image f bias elf_checker_relocations value old)
       (W64 (12400 + bias)) pins`,
  REPEAT GEN_TAC THEN REWRITE_TAC[elf_file_at; GSYM X64_ELF_BYTES_AT_EQ; elf_bytes_at] THEN
  STRIP_TAC THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `i < LENGTH (pins:byte8 list)` ASSUME_TAC THENL
   [MP_TAC (SPECL [`pins:byte8 list`; `i:num`; `x:byte8`] ELF_NTH_SOME_IFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN (fun h -> ACCEPT_TAC (CONJUNCT1 h));
    ALL_TAC] THEN
  SUBGOAL_THEN `i < 1441908` ASSUME_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[ASSUME `LENGTH (pins:byte8 list) = 1441908`]
      (ASSUME `i < LENGTH (pins:byte8 list)`)); ALL_TAC] THEN
  SUBGOAL_THEN `12400 + i < 1493968` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `12400 + 1441908` THEN
    ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `bias + (12400 + i) < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2642696 + bias` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [ADD_SYM] THEN
    REWRITE_TAC[LT_ADD_LCANCEL] THEN
    MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `1493968` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[elf_install_image; X64_W64_OFFSET_W64; U64_W64] THEN
  SUBGOAL_THEN `((12400 + bias) + i) = bias + (12400 + i)` SUBST1_TAC THENL
   [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w)); ALL_TAC] THEN
  SUBGOAL_THEN `(bias + (12400 + i)) MOD WORD64_MOD = bias + (12400 + i)` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(bias + (12400 + i) < bias)` (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[NOT_LT; LE_ADD]; ALL_TAC] THEN
  CONV_TAC (LAND_CONV let_CONV) THEN
  REWRITE_TAC[ADD_SUB2] THEN
  SUBGOAL_THEN
    `elf_relocate elf_checker_relocations value (12400 + i)
       (elf_map_byte elf_checker_loads f (12400 + i) (old (W64 (bias + (12400 + i))))) =
     elf_map_byte elf_checker_loads f (12400 + i) (old (W64 (bias + (12400 + i))))`
    SUBST1_TAC THENL
   [MATCH_MP_TAC ELF_RELOCATE_OUTSIDE THEN X_GEN_TAC `slot:num` THEN DISCH_TAC THEN
    DISJ1_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2633170` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `1493968` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ACCEPT_TAC (CONJUNCT1 (MATCH_MP ELF_CHECKER_RELOCATIONS
        (ASSUME `MEM slot elf_checker_relocations`)))];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `elf_map_byte elf_checker_loads f (12400 + i) (old (W64 (bias + (12400 + i)))) =
     SOME (elf_octet f (12400 + i))` SUBST1_TAC THENL
   [MATCH_MP_TAC ELF_READ_ONLY_MAPPING THEN FIRST_ASSUM ACCEPT_TAC;
    AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_ELF_EMBEDDED_CALL = prove
 (`!f bias value old.
     elf_file_at f 1494948 x64_main_call /\
     2642696 + bias < WORD64_MOD ==>
     x64_bytes_at (elf_install_image f bias elf_checker_relocations value old)
       (x64_call_pc bias) x64_main_call`,
  REPEAT GEN_TAC THEN REWRITE_TAC[elf_file_at; GSYM X64_ELF_BYTES_AT_EQ; elf_bytes_at] THEN
  STRIP_TAC THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `i < 5` ASSUME_TAC THENL
   [MP_TAC (SPECL [`x64_main_call`; `i:num`; `x:byte8`] ELF_NTH_SOME_IFF) THEN
    ASM_REWRITE_TAC[x64_main_call; x64_main_disp; MAP; LENGTH] THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN (fun h -> ACCEPT_TAC (CONJUNCT1 h));
    ALL_TAC] THEN
  SUBGOAL_THEN `1498064 <= 1499044 + i /\ 1499044 + i < 2633648` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `1499044` THEN
      REWRITE_TAC[LE_ADD] THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `1499044 + 5` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `bias + (1499044 + i) < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2642696 + bias` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [ADD_SYM] THEN
    REWRITE_TAC[LT_ADD_LCANCEL] THEN
    MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2633648` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[elf_install_image; x64_call_pc; X64_W64_OFFSET_W64; U64_W64] THEN
  SUBGOAL_THEN `((1499044 + bias) + i) = bias + (1499044 + i)` SUBST1_TAC THENL
   [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w)); ALL_TAC] THEN
  SUBGOAL_THEN `(bias + (1499044 + i)) MOD WORD64_MOD = bias + (1499044 + i)` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(bias + (1499044 + i) < bias)` (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[NOT_LT; LE_ADD]; ALL_TAC] THEN
  CONV_TAC (LAND_CONV let_CONV) THEN
  REWRITE_TAC[ADD_SUB2] THEN
  SUBGOAL_THEN
    `elf_relocate elf_checker_relocations value (1499044 + i)
       (elf_map_byte elf_checker_loads f (1499044 + i) (old (W64 (bias + (1499044 + i))))) =
     elf_map_byte elf_checker_loads f (1499044 + i) (old (W64 (bias + (1499044 + i))))`
    SUBST1_TAC THENL
   [MATCH_MP_TAC ELF_RELOCATE_OUTSIDE THEN X_GEN_TAC `slot:num` THEN DISCH_TAC THEN
    DISJ1_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2633170` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `1499044 + 5` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
      ACCEPT_TAC (CONJUNCT1 (MATCH_MP ELF_CHECKER_RELOCATIONS
        (ASSUME `MEM slot elf_checker_relocations`)))];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `elf_map_byte elf_checker_loads f (1499044 + i) (old (W64 (bias + (1499044 + i)))) =
     SOME (elf_octet f ((1499044 + i) - 4096))` SUBST1_TAC THENL
   [MATCH_MP_TAC ELF_EXECUTABLE_MAPPING THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    AP_TERM_TAC THEN
    SUBGOAL_THEN `(1499044 + i) - 4096 = 1494948 + i` SUBST1_TAC THENL
     [SUBGOAL_THEN `1499044 + i = 4096 + (1494948 + i)` SUBST1_TAC THENL
       [REWRITE_TAC[ADD_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[ADD_SUB2]];
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: Two-Buffer Physical Call Construction (`AguaLBufferCall.v`) &     *)
(* Concrete 4 MiB / 4 GiB / 64 TiB Witness Layout (`AguaLELFChecker.v`)      *)
(* ------------------------------------------------------------------------- *)
let agua_put_buffer = new_definition
 `agua_put_buffer (start:num) (xs:byte8 list) (old:word64->byte8 option) (a:word64) =
    let x = U64 a in
    if x < start then old a
    else match elf_nth xs (x - start) with
         | SOME b -> SOME b
         | NONE -> old a`;;

let AGUA_BUFFER_BYTE = prove
 (`!start xs old i b.
     start + i < WORD64_MOD /\ elf_nth xs i = SOME b ==>
     agua_put_buffer start xs old (W64 (start + i)) = SOME b`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[agua_put_buffer; U64_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `(start + i) MOD WORD64_MOD = start + i` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(start + i < start)` (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[NOT_LT; LE_ADD]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ADD_SUB2]);;

let AGUA_BUFFER_OUTSIDE = prove
 (`!start xs old x.
     x < WORD64_MOD /\ (x < start \/ start + LENGTH xs <= x) ==>
     agua_put_buffer start xs old (W64 x) = old (W64 x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[agua_put_buffer; U64_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `x MOD WORD64_MOD = x` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[];
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `LENGTH (xs:byte8 list) <= x - start` ASSUME_TAC THENL
     [MP_TAC (REWRITE_RULE[LE_EXISTS] (ASSUME `start + LENGTH (xs:byte8 list) <= x`)) THEN
      DISCH_THEN (X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
      REWRITE_TAC[GSYM ADD_ASSOC; ADD_SUB2; LE_ADD];
      ALL_TAC] THEN
    SUBGOAL_THEN `elf_nth (xs:byte8 list) (x - start) = NONE` (fun h -> REWRITE_TAC[h]) THEN
    DISJ_CASES_THEN2 ACCEPT_TAC (X_CHOOSE_THEN `b:byte8` ASSUME_TAC)
      (ISPEC `elf_nth (xs:byte8 list) (x - start)` (cases "option")) THEN
    MP_TAC (SPECL [`xs:byte8 list`; `x - start`; `b:byte8`] ELF_NTH_SOME_IFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN (fun h ->
      MP_TAC (CONJUNCT1 h) THEN ASM_REWRITE_TAC[GSYM NOT_LE])]);;

let agua_blank = new_definition
 `agua_blank (base:num) (size:num) (sp:num) (old:word64->byte8 option) (a:word64) =
    let x = U64 a in
    if (base <= x /\ x < base + size) \/ (sp - 24 <= x /\ x < sp + 8) then
      SOME (B8 0)
    else old a`;;

let AGUA_BLANK_BYTE = prove
 (`!base size sp old x.
     x < WORD64_MOD /\
     ((base <= x /\ x < base + size) \/ (sp - 24 <= x /\ x < sp + 8)) ==>
     agua_blank base size sp old (W64 x) = SOME (B8 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[agua_blank; U64_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `x MOD WORD64_MOD = x` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]]);;

let agua_buffers = new_definition
 `agua_buffers base size ip pp sp input pins old =
    agua_put_buffer pp pins (agua_put_buffer ip input (agua_blank base size sp old))`;;

(* Concrete 4 MiB / 4 GiB / 64 TiB witness layout (`AguaLELFChecker.v`) *)
let agua_witness_bias      = new_definition `agua_witness_bias      = 4194304`;;
let agua_witness_heap_base = new_definition `agua_witness_heap_base = 4294967296`;;
let agua_witness_heap_size = new_definition `agua_witness_heap_size = 6253472382992`;;
let agua_witness_input_base = new_definition
 `agua_witness_input_base = agua_witness_heap_base + agua_witness_heap_size`;;
let agua_witness_pin_base = new_definition
 `agua_witness_pin_base (input:byte8 list) = agua_witness_input_base + LENGTH input`;;
let agua_witness_stack_ptr = new_definition `agua_witness_stack_ptr = 70368744177688`;;

let AGUA_WITNESS_LAYOUT_SEPARATED = prove
 (`!input pins.
     LENGTH (input:byte8 list) + LENGTH (pins:byte8 list) <= 64110976827376 ==>
     2642696 + agua_witness_bias <= agua_witness_heap_base /\
     agua_witness_heap_base + agua_witness_heap_size <= agua_witness_input_base /\
     agua_witness_input_base + LENGTH input <= agua_witness_pin_base input /\
     agua_witness_pin_base input + LENGTH pins + 24 <= agua_witness_stack_ptr /\
     agua_witness_stack_ptr + 8 < WORD64_MOD /\
     elf_separated agua_witness_bias (\p. agua_witness_heap_base <= U64 p)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[agua_witness_bias; agua_witness_heap_base; agua_witness_heap_size;
              agua_witness_input_base; agua_witness_pin_base; agua_witness_stack_ptr;
              WORD64_MOD; elf_separated] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[LE_REFL];
    REWRITE_TAC[LE_REFL];
    SUBGOAL_THEN
      `((4294967296 + 6253472382992) + LENGTH (input:byte8 list)) + LENGTH (pins:byte8 list) + 24 =
       (4294967296 + 6253472382992 + 24) + (LENGTH input + LENGTH pins)` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `(4294967296 + 6253472382992 + 24) + 64110976827376` THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[LE_ADD_LCANCEL];
        CONV_TAC NUM_REDUCE_CONV]];
    CONV_TAC NUM_REDUCE_CONV;
    X_GEN_TAC `p:word64` THEN DISCH_TAC THEN DISJ2_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `4294967296` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: Stack-Push Text Preservation & Full `main` CALL -> Checker Exec   *)
(* ------------------------------------------------------------------------- *)
let X64_CALL_STATE_TEXT_LOADED = prove
 (`!tbase text d retpc.
     tbase + LENGTH text < WORD64_MOD /\
     (U64 (x64_call_sp d) + 8 <= tbase \/ tbase + LENGTH text <= U64 (x64_call_sp d)) /\
     U64 (x64_call_sp d) + 8 < WORD64_MOD /\
     x64_loaded_image (x64_text_image tbase text) (x64_dmem d) ==>
     x64_loaded_image (x64_text_image tbase text) (x64_dmem (x64_call_state d retpc))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[x64_loaded_image; x64_call_state; x64_set_mem; x64_set_reg; x64_dmem] THEN
  X_GEN_TAC `a:word64` THEN X_GEN_TAC `b:byte8` THEN DISCH_TAC THEN
  SUBGOAL_THEN `tbase <= U64 a /\ U64 a < tbase + LENGTH (text:byte8 list)` STRIP_ASSUME_TAC THENL
   [MP_TAC (MATCH_MP X64_TEXT_IMAGE_CELL (ASSUME `x64_text_image tbase text a = SOME b`)) THEN
    DISCH_THEN (X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    REWRITE_TAC[LE_ADD; LT_ADD_LCANCEL] THEN
    MATCH_MP_TAC ELF_NTH_LT THEN EXISTS_TAC `b:byte8` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
    `x64_store 8 (x64_dmem d) (x64_call_sp d) (U64 retpc) a = x64_dmem d a` SUBST1_TAC THENL
   [MATCH_MP_TAC X64_STORE_OUTSIDE THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    DISCH_THEN (fun heq ->
      MP_TAC (AP_TERM `U64` heq) THEN
      REWRITE_TAC[w64_offset; U64_W64] THEN
      SUBGOAL_THEN `(U64 (x64_call_sp d) + j) MOD WORD64_MOD = U64 (x64_call_sp d) + j`
        SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN MATCH_MP_TAC LT_TRANS THEN
        EXISTS_TAC `U64 (x64_call_sp d) + 8` THEN
        ASM_REWRITE_TAC[LT_ADD_LCANCEL];
        ALL_TAC] THEN
      DISCH_TAC THEN
      DISJ_CASES_TAC (ASSUME `U64 (x64_call_sp d) + 8 <= tbase \/
                              tbase + LENGTH (text:byte8 list) <= U64 (x64_call_sp d)`) THENL
       [SUBGOAL_THEN `U64 a < tbase` MP_TAC THENL
         [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LTE_TRANS THEN
          EXISTS_TAC `U64 (x64_call_sp d) + 8` THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL];
          ASM_REWRITE_TAC[GSYM NOT_LE]];
        SUBGOAL_THEN `tbase + LENGTH (text:byte8 list) <= U64 a` MP_TAC THENL
         [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_TRANS THEN
          EXISTS_TAC `U64 (x64_call_sp d)` THEN ASM_REWRITE_TAC[LE_ADD];
          ASM_REWRITE_TAC[GSYM NOT_LT]]]);
    MP_TAC (REWRITE_RULE[x64_loaded_image]
      (ASSUME `x64_loaded_image (x64_text_image tbase text) (x64_dmem d)`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* Capstone: Full pinned-35-slot ELF64 `main` CALL -> `ca_start` numeric execution *)
let X64_PINNED_ELF_MAIN_CALL_NUMERIC_EXECUTION = prove
 (`!f text bias value old xs P Q d stackOld.
     elf_extent f = 2711704 /\
     elf_file_at f 1494948 x64_main_call /\
     elf_file_at f 1496380 text /\
     LENGTH text = 1132694 /\
     2642696 + bias < WORD64_MOD /\
     x64_sized_layout 1500476 xs /\
     x64_total_bytes xs <= 1132694 /\
     x64_closed_targets xs /\
     x64_decoded_rows x64_decode_at (x64_sized_labels 1500476 xs)
       (x64_text_image 1500476 text) 1500476 xs /\
     x64_dmem d = elf_install_image f bias elf_checker_relocations value old /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME stackOld /\
     U64 (x64_call_sp d) + 8 < WORD64_MOD /\
     (U64 (x64_call_sp d) + 8 <= 1500476 + bias \/
      2633170 + bias <= U64 (x64_call_sp d)) /\
     (!x y. P x /\ x64_state_overlay (x64_text_image (1500476 + bias) text) x y ==> Q y) /\
     x64_ev (x64_sized_exec (1500476 + bias) xs) P
       (MK_x64_state
          (x64_hidden (x64_text_image (1500476 + bias) text)
             (x64_call_state d (x64_return_pc bias)))
          (x64_start_pc bias)) ==>
     x64_terminates (x64_numeric_step x64_numeric_decode x64_numeric_target) Q
       (MK_x64_state d (x64_call_pc bias)) /\ (?t. Q t)`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(1500476 + bias) + LENGTH (text:byte8 list) = 2633170 + bias` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(1500476 + bias) + 1132694 = (1500476 + 1132694) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(1500476 + bias) + LENGTH (text:byte8 list) < WORD64_MOD` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2642696 + bias` THEN
    ASM_REWRITE_TAC[LT_ADD_RCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `(1500476 + bias) + x64_total_bytes xs < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `(1500476 + bias) + LENGTH (text:byte8 list)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[LE_ADD_LCANCEL]; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `x64_loaded_image (x64_text_image (1500476 + bias) text)
       (x64_dmem (x64_call_state d (x64_return_pc bias)))` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_CALL_STATE_TEXT_LOADED THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC X64_PINNED_ELF_INSTALLED_TEXT_LOADED THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `x64_terminates (x64_numeric_step x64_numeric_decode x64_numeric_target) Q
       (MK_x64_state (x64_call_state d (x64_return_pc bias)) (x64_start_pc bias)) /\
     (?t. Q t)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC X64_CONCRETE_CHECKER_NUMERIC_EXECUTION THEN
    MAP_EVERY EXISTS_TAC
      [`1500476 + bias`; `xs:(x64_dir#num) list`;
       `x64_text_image (1500476 + bias) text`; `P:x64_state->bool`] THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC X64_SIZED_LAYOUT_REBASE THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC X64_DECODED_ROWS_REBASE THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_NUMERIC_STEP_MONO;
      MATCH_MP_TAC X64_MAIN_CALL_STEP THEN EXISTS_TAC `stackOld:num` THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC X64_ELF_EMBEDDED_CALL THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC]];
    EXISTS_TAC `t:x64_state` THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_elf_main_call_theorems =
 [ "X64_MAIN_DISP_READ", X64_MAIN_DISP_READ;
   "X64_MAIN_RETURN_OFFSET", X64_MAIN_RETURN_OFFSET;
   "X64_MAIN_CALL_TARGET", X64_MAIN_CALL_TARGET;
   "X64_MAIN_CALL_DECODE", X64_MAIN_CALL_DECODE;
   "X64_MAIN_CALL_STEP", X64_MAIN_CALL_STEP;
   "ELF_READ_ONLY_MAPPING", ELF_READ_ONLY_MAPPING;
   "ELF_EXECUTABLE_MAPPING", ELF_EXECUTABLE_MAPPING;
   "X64_ELF_EMBEDDED_PINS", X64_ELF_EMBEDDED_PINS;
   "X64_ELF_EMBEDDED_CALL", X64_ELF_EMBEDDED_CALL;
   "AGUA_BUFFER_BYTE", AGUA_BUFFER_BYTE;
   "AGUA_BUFFER_OUTSIDE", AGUA_BUFFER_OUTSIDE;
   "AGUA_BLANK_BYTE", AGUA_BLANK_BYTE;
   "AGUA_WITNESS_LAYOUT_SEPARATED", AGUA_WITNESS_LAYOUT_SEPARATED;
   "X64_CALL_STATE_TEXT_LOADED", X64_CALL_STATE_TEXT_LOADED;
   "X64_PINNED_ELF_MAIN_CALL_NUMERIC_EXECUTION", X64_PINNED_ELF_MAIN_CALL_NUMERIC_EXECUTION ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 ELF main call theorem: " ^ name);
      Printf.printf "[X64 ELF MAIN CALL VERIFIED] %s\n%!" name)
    x64_elf_main_call_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_elf_main_call";;
