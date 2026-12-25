(* ========================================================================= *)
(* x64_numeric_output_plt.ml: Faithful HOL Light port of `X64PLTImage.v`,    *)
(* `X64PLTExecution.v`, `X64OutputCalls.v`, `X64OutputDispatch.v`,           *)
(* `X64OutputPaths.v`, and `X64PLTDispatch.v` over genuine fixed-width       *)
(* `word64`/`byte8` and the concrete label-free x86-64 byte machine.         *)
(*                                                                           *)
(* Proves (53 zero-MESON theorems):                                          *)
(*   - Part 1 (`X64PLTImage.v`): concrete `printf@PLT` (`FF 25 32 23 00 00`  *)
(*     at VA `2633456 + bias`) & `puts@PLT` (`FF 25 DA 22 00 00` at VA       *)
(*     `2633632 + bias`) stubs, exact relocation byte preservation           *)
(*     (`X64_ELF_RELOCATED_BYTE`, `X64_SHIFTED_BYTE`), general 8-byte GOT    *)
(*     slot retention across ALL 35 pinned ELF64 relocation slots            *)
(*     (`X64_ELF_RETAINED_SLOT`), executable `.plt` slice preservation       *)
(*     (`X64_ELF_RETAINED_PLT_BYTES`, `X64_ELF_LOAD_PLT`), and 8-byte stack  *)
(*     store disjointness (`X64_STORE_PRESERVES_PLT_LOADED`,                 *)
(*     `X64_STORE_PRESERVES_OUTPUT_LOADED`).                                 *)
(*   - Part 2 (`X64PLTExecution.v`): RIP-relative indirect `JMP [RIP+disp32]`*)
(*     (`FF /4`) decoder & `x64_plt_step` operational machine extending      *)
(*     `x64_output_step` (`X64_PLT_STEP_MONO`, `X64_PLT_STEP_LIFT_OUTPUT`,   *)
(*     `X64_PLT_TERMINATES_LIFT_OUTPUT`), concrete `printf@PLT` -> GOT slot  *)
(*     `2642472 + bias` -> `value 2642472` (`X64_PLT_PRINTF_STEP`) and       *)
(*     `puts@PLT` -> GOT slot `2642560 + bias` -> `value 2642560`            *)
(*     (`X64_PLT_PUTS_STEP`).                                                *)
(*   - Part 3 (`X64OutputCalls.v`, `X64OutputDispatch.v`, `X64OutputPaths.v`):*)
(*     concrete byte decoding & multi-step execution of all post-guard       *)
(*     dispatch arms (`X64_OUTPUT_DISPATCH_RESOURCE`,                        *)
(*     `X64_OUTPUT_DISPATCH_OTHER`, `X64_OUTPUT_RESOURCE_CALL`,              *)
(*     `X64_OUTPUT_OK_CALL`, `X64_OUTPUT_TAGGED_ENTRY`).                     *)
(*   - Part 4 (`X64PLTDispatch.v` & End-to-End ELF64-to-Libc Capstone):      *)
(*     `X64_PLT_ACCEPT_TO_LIBC`, `X64_PLT_RESOURCE_TO_LIBC`,                 *)
(*     `X64_PLT_OK_TO_LIBC`, and `X64_PINNED_ELF_MAIN_ACCEPT_LIBC_EXECUTION` *)
(*     executing end-to-end from `main`'s `CALL ca_start` -> checker ->      *)
(*     10-step `main` tail -> 5-step `print_verdict` guard -> 2-step accept  *)
(*     arm -> `puts@PLT` indirect JMP through GOT slot `2642560 + bias` to   *)
(*     resolved libc `puts` address `value 2642560`!                         *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats, zero MESON.                                          *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open X64_elf_mapping;;
open X64_elf_call;;
open X64_caller_verdict;;
open X64_main_tail;;
open Agua_checker_abi_result;;
open X64_elf_sparse;;
open X64_code_overlay;;
open X64_loaded_execution;;
open X64_numeric_execution;;
open X64_sized_host;;
open X64_decode_checker;;
open X64_elf_checker_exec;;
open X64_elf_relocations;;
open X64_elf_main_call;;
open X64_numeric_print_guard;;
open X64_numeric_main_tail_elf;;
open X64_numeric_output_return;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Concrete PLT Stubs & GOT Relocation Retention (`X64PLTImage.v`)   *)
(* ------------------------------------------------------------------------- *)
let x64_plt_printf_jump = new_definition
 `x64_plt_printf_jump : byte8 list = MAP B8 [255; 37; 50; 35; 0; 0]`;;

let x64_plt_puts_jump = new_definition
 `x64_plt_puts_jump : byte8 list = MAP B8 [255; 37; 218; 34; 0; 0]`;;

let x64_plt_file = new_definition
 `x64_plt_file (f:elf_file) <=>
    elf_file_at f 2629360 x64_plt_printf_jump /\
    elf_file_at f 2629536 x64_plt_puts_jump`;;

let x64_plt_loaded = new_definition
 `x64_plt_loaded (bias:num) (value:num->word64) (m:word64->byte8 option) <=>
    x64_bytes_at m (W64 (2633456 + bias)) x64_plt_printf_jump /\
    x64_bytes_at m (W64 (2633632 + bias)) x64_plt_puts_jump /\
    x64_load 8 m (W64 (2642472 + bias)) = SOME (U64 (value 2642472)) /\
    x64_load 8 m (W64 (2642560 + bias)) = SOME (U64 (value 2642560))`;;

let X64_ELF_OUTPUT_SLOTS = prove
 (`MEM 2642472 elf_checker_relocations /\ MEM 2642560 elf_checker_relocations`,
  REWRITE_TAC[elf_checker_relocations; MEM] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_RELOCATED_BYTE = prove
 (`!slots slot va value old.
     elf_nodup slots /\
     MEM slot slots /\
     (!other. MEM other slots /\ ~(other = slot) ==>
              other + 8 <= slot \/ slot + 8 <= other) /\
     slot <= va /\ va < slot + 8 ==>
     elf_relocate slots value va old =
     SOME (B8 (U64 (value slot) DIV (2 EXP (8 * (va - slot)))))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[elf_nodup; MEM; elf_relocate] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
    (CONJUNCTS_THEN2 (DISJ_CASES_THEN2 (fun heq -> SUBST_ALL_TAC (SYM heq)) ASSUME_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THENL
   [SUBGOAL_THEN `elf_inside va slot 8` (fun h -> REWRITE_TAC[h]) THENL
     [REWRITE_TAC[elf_inside] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      CONV_TAC (LAND_CONV let_CONV) THEN
      MATCH_MP_TAC ELF_RELOCATE_OUTSIDE THEN X_GEN_TAC `other:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(other:num = slot)` ASSUME_TAC THENL
       [DISCH_THEN (fun heq -> MP_TAC (ASSUME `~MEM (slot:num) t`) THEN
          REWRITE_TAC[GSYM heq] THEN ASM_REWRITE_TAC[]);
        ALL_TAC] THEN
      FIRST_X_ASSUM (MP_TAC o SPEC `other:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
       [DISJ2_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `slot:num` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISJ1_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `slot + 8` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    CONV_TAC (LAND_CONV let_CONV) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `other:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let X64_SHIFTED_BYTE = prove
 (`!i x. B8 (x DIV (2 EXP (8 * i))) = x64_byte_at i x`,
  INDUCT_TAC THEN GEN_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; EXP; DIV_1; x64_byte_at];
    REWRITE_TAC[x64_byte_at] THEN
    FIRST_X_ASSUM (fun ih -> GEN_REWRITE_TAC RAND_CONV [GSYM ih]) THEN
    AP_TERM_TAC THEN REWRITE_TAC[DIV_DIV] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `256 = 2 EXP 8` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN
    REWRITE_TAC[MULT_CLAUSES] THEN MATCH_ACCEPT_TAC ADD_SYM]);;

let X64_ELF_RETAINED_SLOT = prove
 (`!f bias value old slot.
     MEM slot elf_checker_relocations /\
     2642696 + bias < WORD64_MOD ==>
     x64_load 8 (elf_install_image f bias elf_checker_relocations value old)
       (W64 (slot + bias)) = SOME (U64 (value slot))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
    `SOME (U64 ((value:num->word64) (slot:num))) =
     SOME (U64 (value slot) MOD bytes_modulus 8)`
    SUBST1_TAC THENL
   [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[BYTES_MODULUS_8] THEN
    MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[U64_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_LOAD_CELLS THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC (MATCH_MP ELF_CHECKER_RELOCATIONS (ASSUME `MEM slot elf_checker_relocations`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `bias + (slot + j) < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2642696 + bias` THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC RAND_CONV [ADD_SYM] THEN
    REWRITE_TAC[LT_ADD_LCANCEL] THEN MATCH_MP_TAC LTE_TRANS THEN
    EXISTS_TAC `slot + 8` THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL];
    ALL_TAC] THEN
  REWRITE_TAC[elf_install_image; X64_W64_OFFSET_W64; U64_W64] THEN
  SUBGOAL_THEN `(slot + bias) + j = bias + (slot + j)` SUBST1_TAC THENL
   [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w)); ALL_TAC] THEN
  SUBGOAL_THEN `(bias + (slot + j)) MOD WORD64_MOD = bias + (slot + j)` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(bias + (slot + j) < bias)` (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[NOT_LT; LE_ADD]; ALL_TAC] THEN
  CONV_TAC (LAND_CONV let_CONV) THEN REWRITE_TAC[ADD_SUB2] THEN
  SUBGOAL_THEN
    `elf_relocate elf_checker_relocations value (slot + j)
       (elf_map_byte elf_checker_loads f (slot + j) (old (W64 (bias + (slot + j))))) =
     SOME (B8 (U64 (value slot) DIV (2 EXP (8 * ((slot + j) - slot)))))`
    SUBST1_TAC THENL
   [MATCH_MP_TAC X64_ELF_RELOCATED_BYTE THEN
    REWRITE_TAC[ELF_CHECKER_SLOTS_SEPARATE; LE_ADD; LT_ADD_LCANCEL] THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `other:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC (CONJUNCT2 ELF_CHECKER_SLOTS_SEPARATE) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ADD_SUB2; X64_SHIFTED_BYTE]]);;

let X64_ELF_RETAINED_PLT_BYTES = prove
 (`!f pos xs bias value old.
     elf_file_at f pos xs /\
     1498064 <= pos + 4096 /\
     pos + 4096 + LENGTH xs <= 2633648 /\
     2642696 + bias < WORD64_MOD ==>
     x64_bytes_at (elf_install_image f bias elf_checker_relocations value old)
       (W64 ((pos + 4096) + bias)) xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[elf_file_at; GSYM X64_ELF_BYTES_AT_EQ; elf_bytes_at] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `i < LENGTH (xs:byte8 list)` ASSUME_TAC THENL
   [MATCH_MP_TAC ELF_NTH_LT THEN EXISTS_TAC `x:byte8` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `1498064 <= (pos + 4096) + i /\ (pos + 4096) + i < 2633648` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `pos + 4096` THEN
      ASM_REWRITE_TAC[LE_ADD];
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `pos + 4096 + LENGTH (xs:byte8 list)` THEN
      ASM_REWRITE_TAC[ADD_ASSOC; LT_ADD_LCANCEL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `bias + ((pos + 4096) + i) < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2642696 + bias` THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC RAND_CONV [ADD_SYM] THEN
    REWRITE_TAC[LT_ADD_LCANCEL] THEN MATCH_MP_TAC LT_TRANS THEN
    EXISTS_TAC `2633648` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[elf_install_image; X64_W64_OFFSET_W64; U64_W64] THEN
  SUBGOAL_THEN `((pos + 4096) + bias) + i = bias + ((pos + 4096) + i)` SUBST1_TAC THENL
   [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w)); ALL_TAC] THEN
  SUBGOAL_THEN `(bias + ((pos + 4096) + i)) MOD WORD64_MOD = bias + ((pos + 4096) + i)`
    SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(bias + ((pos + 4096) + i) < bias)` (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[NOT_LT; LE_ADD]; ALL_TAC] THEN
  CONV_TAC (LAND_CONV let_CONV) THEN REWRITE_TAC[ADD_SUB2] THEN
  SUBGOAL_THEN
    `elf_relocate elf_checker_relocations value ((pos + 4096) + i)
       (elf_map_byte elf_checker_loads f ((pos + 4096) + i)
          (old (W64 (bias + ((pos + 4096) + i))))) =
     elf_map_byte elf_checker_loads f ((pos + 4096) + i)
       (old (W64 (bias + ((pos + 4096) + i))))`
    SUBST1_TAC THENL
   [MATCH_MP_TAC ELF_RELOCATE_OUTSIDE THEN X_GEN_TAC `slot:num` THEN DISCH_TAC THEN
    DISJ1_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2633648` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC (MATCH_MP ELF_CHECKER_WRITABLE_SLOT (ASSUME `MEM slot elf_checker_relocations`)) THEN
      DISCH_THEN (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
       [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2637744` THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642320` THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `elf_map_byte elf_checker_loads f ((pos + 4096) + i)
       (old (W64 (bias + ((pos + 4096) + i)))) =
     SOME (elf_octet f (((pos + 4096) + i) - 4096))` SUBST1_TAC THENL
   [MATCH_MP_TAC ELF_EXECUTABLE_MAPPING THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    AP_TERM_TAC THEN
    SUBGOAL_THEN `((pos + 4096) + i) - 4096 = pos + i` SUBST1_TAC THENL
     [SUBGOAL_THEN `(pos + 4096) + i = 4096 + (pos + i)` SUBST1_TAC THENL
       [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w)); REWRITE_TAC[ADD_SUB2]];
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

let X64_ELF_LOAD_PLT = prove
 (`!f bias value old.
     x64_plt_file f /\
     2642696 + bias < WORD64_MOD ==>
     x64_plt_loaded bias value
       (elf_install_image f bias elf_checker_relocations value old)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_plt_file; x64_plt_loaded] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `W64 (2633456 + bias) = W64 ((2629360 + 4096) + bias)` SUBST1_TAC THENL
     [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC X64_ELF_RETAINED_PLT_BYTES THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[x64_plt_printf_jump; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    SUBGOAL_THEN `W64 (2633632 + bias) = W64 ((2629536 + 4096) + bias)` SUBST1_TAC THENL
     [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC X64_ELF_RETAINED_PLT_BYTES THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[x64_plt_puts_jump; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    MATCH_MP_TAC X64_ELF_RETAINED_SLOT THEN
    REWRITE_TAC[X64_ELF_OUTPUT_SLOTS] THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_ELF_RETAINED_SLOT THEN
    REWRITE_TAC[X64_ELF_OUTPUT_SLOTS] THEN FIRST_ASSUM ACCEPT_TAC]);;

(* Reusable disjoint stack-store frame lemmas *)
let X64_STORE_DISJOINT_BYTES_BELOW = prove
 (`!m base_va xs bias sp v.
     x64_bytes_at m (W64 (base_va + bias)) xs /\
     base_va + LENGTH xs <= 2642696 /\
     2642696 + bias <= sp /\
     sp + 8 < WORD64_MOD ==>
     x64_bytes_at (x64_store 8 m (W64 sp) v) (W64 (base_va + bias)) xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[X64_BYTES_AT_INDEX] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
    `x64_store 8 m (W64 sp) v (w64_offset (W64 (base_va + bias)) i) =
     m (w64_offset (W64 (base_va + bias)) i)` SUBST1_TAC THENL
   [MATCH_MP_TAC X64_STORE_OUTSIDE THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    DISCH_THEN (fun heq ->
      MP_TAC (AP_TERM `U64` heq) THEN
      REWRITE_TAC[X64_W64_OFFSET_W64; U64_W64] THEN
      SUBGOAL_THEN `(base_va + bias) + i < sp` ASSUME_TAC THENL
       [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
         [SUBGOAL_THEN `(base_va + bias) + i = (base_va + i) + bias` SUBST1_TAC THENL
           [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
            REWRITE_TAC[LT_ADD_RCANCEL] THEN MATCH_MP_TAC LTE_TRANS THEN
            EXISTS_TAC `base_va + LENGTH (xs:byte8 list)` THEN
            ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN `(base_va + bias) + i < WORD64_MOD` ASSUME_TAC THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 8` THEN
          ASM_REWRITE_TAC[LE_ADD]];
        ALL_TAC] THEN
      SUBGOAL_THEN `sp + j < WORD64_MOD` ASSUME_TAC THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 8` THEN
        ASM_REWRITE_TAC[LT_ADD_LCANCEL];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(base_va + bias) + i < sp + j` MP_TAC THENL
       [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN
        ASM_REWRITE_TAC[LE_ADD];
        ASM_REWRITE_TAC[LT_REFL]]);
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_LOAD_STORE_DISJOINT = prove
 (`!n m a1 a2 w.
     (!i j. i < n /\ j < 8 ==> ~(w64_offset a1 i = w64_offset a2 j)) ==>
     x64_load n (x64_store 8 m a2 w) a1 = x64_load n m a1`,
  INDUCT_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC[x64_load] THEN
  SUBGOAL_THEN `x64_store 8 m a2 w a1 = m a1` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_STORE_OUTSIDE THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC (SPECL [`0`; `j:num`]
      (ASSUME `!i j. i < SUC n /\ j < 8 ==> ~(w64_offset a1 i = w64_offset a2 j)`)) THEN
    REWRITE_TAC[LT_0; W64_OFFSET_0; ASSUME `j < 8`] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_load n (x64_store 8 m a2 w) (w64_add a1 (W64 1)) =
                x64_load n m (w64_add a1 (W64 1))` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN X_GEN_TAC `j:num` THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MP_TAC (SPECL [`SUC i`; `j:num`]
      (ASSUME `!i j. i < SUC n /\ j < 8 ==> ~(w64_offset a1 i = w64_offset a2 j)`)) THEN
    REWRITE_TAC[LT_SUC; W64_OFFSET_SUC; ASSUME `i < n`; ASSUME `j < 8`] THEN
    DISCH_THEN ACCEPT_TAC;
    ASM_REWRITE_TAC[]]);;

let X64_STORE_DISJOINT_LOAD8_BELOW = prove
 (`!m slot_va bias sp v w.
     x64_load 8 m (W64 (slot_va + bias)) = SOME w /\
     slot_va + 8 <= 2642696 /\
     2642696 + bias <= sp /\
     sp + 8 < WORD64_MOD ==>
     x64_load 8 (x64_store 8 m (W64 sp) v) (W64 (slot_va + bias)) = SOME w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
    `x64_load 8 (x64_store 8 m (W64 sp) v) (W64 (slot_va + bias)) =
     x64_load 8 m (W64 (slot_va + bias))` SUBST1_TAC THENL
   [MATCH_MP_TAC X64_LOAD_STORE_DISJOINT THEN
    X_GEN_TAC `i:num` THEN X_GEN_TAC `j:num` THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    DISCH_THEN (fun heq ->
      MP_TAC (AP_TERM `U64` heq) THEN
      REWRITE_TAC[X64_W64_OFFSET_W64; U64_W64] THEN
      SUBGOAL_THEN `(slot_va + bias) + i < sp` ASSUME_TAC THENL
       [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
         [SUBGOAL_THEN `(slot_va + bias) + i = (slot_va + i) + bias` SUBST1_TAC THENL
           [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
            REWRITE_TAC[LT_ADD_RCANCEL] THEN MATCH_MP_TAC LTE_TRANS THEN
            EXISTS_TAC `slot_va + 8` THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN `(slot_va + bias) + i < WORD64_MOD` ASSUME_TAC THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 8` THEN
          ASM_REWRITE_TAC[LE_ADD]];
        ALL_TAC] THEN
      SUBGOAL_THEN `sp + j < WORD64_MOD` ASSUME_TAC THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 8` THEN
        ASM_REWRITE_TAC[LT_ADD_LCANCEL];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(slot_va + bias) + i < sp + j` MP_TAC THENL
       [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN
        ASM_REWRITE_TAC[LE_ADD];
        ASM_REWRITE_TAC[LT_REFL]]);
    FIRST_ASSUM ACCEPT_TAC]);;

let X64_STORE_PRESERVES_PLT_LOADED = prove
 (`!m bias value sp v.
     x64_plt_loaded bias value m /\
     2642696 + bias <= sp /\
     sp + 8 < WORD64_MOD ==>
     x64_plt_loaded bias value (x64_store 8 m (W64 sp) v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_plt_loaded] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[x64_plt_printf_jump; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[x64_plt_puts_jump; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_STORE_DISJOINT_LOAD8_BELOW THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_STORE_DISJOINT_LOAD8_BELOW THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_STORE_PRESERVES_OUTPUT_LOADED = prove
 (`!m bias sp v.
     x64_output_loaded m bias /\
     2642696 + bias <= sp /\
     sp + 8 < WORD64_MOD ==>
     x64_output_loaded (x64_store 8 m (W64 sp) v) bias`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_output_loaded] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[X64_OUTPUT_TEXT_LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Part 2: Indirect RIP-Relative `FF /4` PLT Machine (`X64PLTExecution.v`)   *)
(* ------------------------------------------------------------------------- *)
let x64_indirect_jump = new_definition
 `x64_indirect_jump (xs:byte8 list) : word64 option =
    match xs with
    | CONS op (CONS modrm delta) ->
        if U8 op = 255 /\ U8 modrm = 37 then x64_signed_le_w64 4 delta else NONE
    | _ -> NONE`;;

let x64_plt_step = new_definition
 `x64_plt_step (P:x64_state->bool) (s:x64_state) : bool =
    let p = x64_pc s in
    let d = x64_machine s in
    let xs = x64_current_bytes (x64_dmem d) p 15 in
    match x64_numeric_decode p xs with
    | SOME (ins, width) ->
        let n = w64_offset p width in
        x64_interp_all (\sym. x64_numeric_target p xs) n ins d
          (\t. P (MK_x64_state t n)) (\q t. P (MK_x64_state t q))
    | NONE ->
        match x64_decode_extra xs with
        | SOME (op, width) -> x64_run_extra_all d (w64_offset p width) op P
        | NONE ->
            match x64_indirect_jump xs with
            | SOME disp ->
                let n = w64_offset p 6 in
                x64_read_mem_all 8 d (w64_add n disp) (\target e. P (MK_x64_state e target))
            | NONE -> F`;;

let X64_PLT_STEP_MONO = prove
 (`!P Q. (!s. P s ==> Q s) ==> (!s. x64_plt_step P s ==> x64_plt_step Q s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `s:x64_state` THEN
  REWRITE_TAC[x64_plt_step; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  DISJ_CASES_THEN2
    (fun h -> REWRITE_TAC[h] THEN
      DISJ_CASES_THEN2
        (fun h2 -> REWRITE_TAC[h2] THEN
          DISJ_CASES_THEN2
            (fun h3 -> REWRITE_TAC[h3])
            (X_CHOOSE_THEN `disp:word64` (fun h3 -> REWRITE_TAC[h3] THEN
              REWRITE_TAC[x64_read_mem_all; LET_DEF; LET_END_DEF] THEN
              CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
              DISJ_CASES_THEN2
                (fun h4 -> REWRITE_TAC[h4])
                (X_CHOOSE_THEN `v:num` (fun h4 -> REWRITE_TAC[h4] THEN
                  BETA_TAC THEN DISCH_TAC THEN
                  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC))
                (ISPEC
                  `x64_load 8 (x64_dmem (x64_machine s)) (w64_add (w64_offset (x64_pc s) 6) disp)`
                  (cases "option"))))
            (ISPEC `x64_indirect_jump (x64_current_bytes (x64_dmem (x64_machine s)) (x64_pc s) 15)`
              (cases "option")))
        (X_CHOOSE_THEN `p:x64_extra#num` (fun h2 -> REWRITE_TAC[h2] THEN
          STRUCT_CASES_TAC (ISPEC `p:x64_extra#num` PAIR_SURJECTIVE) THEN
          REWRITE_TAC[] THEN DISCH_TAC THEN
          MATCH_MP_TAC X64_RUN_EXTRA_MONO THEN EXISTS_TAC `P:x64_state->bool` THEN
          ASM_REWRITE_TAC[]))
        (ISPEC `x64_decode_extra (x64_current_bytes (x64_dmem (x64_machine s)) (x64_pc s) 15)`
          (cases "option")))
    (X_CHOOSE_THEN `p:x64_instr#num` (fun h -> REWRITE_TAC[h] THEN
      STRUCT_CASES_TAC (ISPEC `p:x64_instr#num` PAIR_SURJECTIVE) THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      DISCH_TAC THEN
      MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] X64_INTERP_ALL_MONO) THEN
      MAP_EVERY EXISTS_TAC
        [`\t:x64_data. (P:x64_state->bool) (MK_x64_state t (w64_offset (x64_pc s) y))`;
         `\q:word64. \t:x64_data. (P:x64_state->bool) (MK_x64_state t q)`] THEN
      BETA_TAC THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `t:x64_data` THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `q:word64` THEN X_GEN_TAC `t:x64_data` THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC]))
    (ISPEC `x64_numeric_decode (x64_pc s) (x64_current_bytes (x64_dmem (x64_machine s)) (x64_pc s) 15)`
      (cases "option")));;

let X64_PLT_STEP_LIFT_OUTPUT = prove
 (`!P s. x64_output_step P s ==> x64_plt_step P s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_output_step; x64_plt_step; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  DISJ_CASES_THEN2
    (fun h -> REWRITE_TAC[h] THEN
      DISJ_CASES_THEN2
        (fun h2 -> REWRITE_TAC[h2])
        (X_CHOOSE_THEN `p:x64_extra#num` (fun h2 -> REWRITE_TAC[h2] THEN
          STRUCT_CASES_TAC (ISPEC `p:x64_extra#num` PAIR_SURJECTIVE) THEN
          REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC))
        (ISPEC `x64_decode_extra (x64_current_bytes (x64_dmem (x64_machine s)) (x64_pc s) 15)`
          (cases "option")))
    (X_CHOOSE_THEN `p:x64_instr#num` (fun h -> REWRITE_TAC[h] THEN
      STRUCT_CASES_TAC (ISPEC `p:x64_instr#num` PAIR_SURJECTIVE) THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      DISCH_THEN ACCEPT_TAC))
    (ISPEC `x64_numeric_decode (x64_pc s) (x64_current_bytes (x64_dmem (x64_machine s)) (x64_pc s) 15)`
      (cases "option")));;

let X64_PLT_TERMINATES_LIFT_OUTPUT = prove
 (`!P s. x64_terminates x64_output_step P s ==> x64_terminates x64_plt_step P s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_terminates] THEN
  DISCH_THEN (fun hp ->
    X_GEN_TAC `R:x64_state->bool` THEN
    DISCH_THEN (fun hr ->
      MATCH_MP_TAC hp THEN CONJ_TAC THENL
       [ACCEPT_TAC (CONJUNCT1 hr);
        X_GEN_TAC `u:x64_state` THEN DISCH_TAC THEN
        MATCH_MP_TAC (CONJUNCT2 hr) THEN
        MATCH_MP_TAC X64_PLT_STEP_LIFT_OUTPUT THEN FIRST_ASSUM ACCEPT_TAC])));;

let X64_DECODE_NUM_PLT_PRINTF_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_plt_printf_jump tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_plt_printf_jump] THEN out_num_none_tac);;

let X64_DECODE_EXTRA_PLT_PRINTF_NONE = prove
 (`!tail. x64_decode_extra (APPEND x64_plt_printf_jump tail) = NONE`,
  GEN_TAC THEN REWRITE_TAC[x64_plt_printf_jump] THEN out_extra_eval_tac);;

let X64_DECODE_INDIRECT_PRINTF = prove
 (`!tail. x64_indirect_jump (APPEND x64_plt_printf_jump tail) = SOME (W64 9010)`,
  GEN_TAC THEN
  REWRITE_TAC[x64_plt_printf_jump; MAP; APPEND; x64_indirect_jump; U8_B8; BYTE8_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_NUM_PLT_PUTS_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_plt_puts_jump tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_plt_puts_jump] THEN out_num_none_tac);;

let X64_DECODE_EXTRA_PLT_PUTS_NONE = prove
 (`!tail. x64_decode_extra (APPEND x64_plt_puts_jump tail) = NONE`,
  GEN_TAC THEN REWRITE_TAC[x64_plt_puts_jump] THEN out_extra_eval_tac);;

let X64_DECODE_INDIRECT_PUTS = prove
 (`!tail. x64_indirect_jump (APPEND x64_plt_puts_jump tail) = SOME (W64 8922)`,
  GEN_TAC THEN
  REWRITE_TAC[x64_plt_puts_jump; MAP; APPEND; x64_indirect_jump; U8_B8; BYTE8_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_PLT_INDIRECT_STEP = prove
 (`!bias d a delta slot stub target P.
     (!p tail. x64_numeric_decode p (APPEND stub tail) = NONE) /\
     (!tail. x64_decode_extra (APPEND stub tail) = NONE) /\
     (!tail. x64_indirect_jump (APPEND stub tail) = SOME (W64 delta)) /\
     LENGTH stub <= 15 /\
     a + 6 + delta = slot /\
     x64_bytes_at (x64_dmem d) (W64 (a + bias)) stub /\
     x64_load 8 (x64_dmem d) (W64 (slot + bias)) = SOME (U64 target) /\
     P (MK_x64_state d target) ==>
     x64_plt_step P (MK_x64_state d (W64 (a + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
    `?rest. x64_current_bytes (x64_dmem d) (W64 (a + bias)) 15 = APPEND stub rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[x64_plt_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[x64_read_mem_all; X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `((a + 6) + bias) + delta = slot + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `((a + 6) + bias) + delta = (a + 6 + delta) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w)); ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[W64_U64]]);;

let X64_PLT_PRINTF_STEP = prove
 (`!bias value d P.
     x64_plt_loaded bias value (x64_dmem d) /\
     P (MK_x64_state d (value 2642472)) ==>
     x64_plt_step P (MK_x64_state d (W64 (2633456 + bias)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_plt_loaded] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_PLT_INDIRECT_STEP THEN
  MAP_EVERY EXISTS_TAC [`9010`; `2642472`; `x64_plt_printf_jump`; `(value:num->word64) 2642472`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
   [ACCEPT_TAC X64_DECODE_NUM_PLT_PRINTF_NONE;
    ACCEPT_TAC X64_DECODE_EXTRA_PLT_PRINTF_NONE;
    ACCEPT_TAC X64_DECODE_INDIRECT_PRINTF;
    REWRITE_TAC[x64_plt_printf_jump; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    CONV_TAC NUM_REDUCE_CONV]);;

let X64_PLT_PUTS_STEP = prove
 (`!bias value d P.
     x64_plt_loaded bias value (x64_dmem d) /\
     P (MK_x64_state d (value 2642560)) ==>
     x64_plt_step P (MK_x64_state d (W64 (2633632 + bias)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_plt_loaded] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_PLT_INDIRECT_STEP THEN
  MAP_EVERY EXISTS_TAC [`8922`; `2642560`; `x64_plt_puts_jump`; `(value:num->word64) 2642560`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
   [ACCEPT_TAC X64_DECODE_NUM_PLT_PUTS_NONE;
    ACCEPT_TAC X64_DECODE_EXTRA_PLT_PUTS_NONE;
    ACCEPT_TAC X64_DECODE_INDIRECT_PUTS;
    REWRITE_TAC[x64_plt_puts_jump; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: Remaining Post-Guard Output Paths (`X64OutputPaths.v`)            *)
(* ------------------------------------------------------------------------- *)
let W64_SUB_ZERO_IFF = prove
 (`!a b. U64 (w64_sub a b) = 0 <=> a = b`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[w64_sub; U64_W64] THEN DISCH_TAC THEN
    REWRITE_TAC[W64_EQ_IFF] THEN MATCH_MP_TAC MOD_ADD_CANCEL_SMALL THEN
    MAP_EVERY EXISTS_TAC [`WORD64_MOD`; `WORD64_MOD - U64 b`] THEN
    REWRITE_TAC[WORD64_MOD_NZ; U64_LT] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ADD_SYM] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(WORD64_MOD - U64 b) + U64 b = WORD64_MOD` SUBST1_TAC THENL
     [MATCH_MP_TAC SUB_ADD THEN MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[U64_LT];
      REWRITE_TAC[MOD_REFL]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[W64_SUB_REFL; U64_W64; MOD_0]]);;

let X64_OUTPUT_PRE_OK_SLICES = prove
 (`!m bias.
     x64_output_loaded m bias ==>
     x64_bytes_at m (W64 (1499827 + bias)) x64_out_compare_resource /\
     x64_bytes_at m (W64 (1499831 + bias)) x64_out_branch_resource /\
     x64_bytes_at m (W64 (1499833 + bias)) x64_out_test_status /\
     x64_bytes_at m (W64 (1499836 + bias)) x64_out_branch_tagged /\
     x64_bytes_at m (W64 (1499838 + bias)) x64_out_format_ok /\
     x64_bytes_at m (W64 (1499845 + bias)) x64_out_value_arg /\
     x64_bytes_at m (W64 (1499848 + bias)) x64_out_format_arg /\
     x64_bytes_at m (W64 (1499851 + bias)) x64_out_clear_ok /\
     x64_bytes_at m (W64 (1499853 + bias)) x64_out_call_ok /\
     x64_bytes_at m (W64 (1499879 + bias)) x64_out_format_resource /\
     x64_bytes_at m (W64 (1499886 + bias)) x64_out_call_resource`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_output_loaded; x64_output_text; X64_BYTES_AT_APPEND; X64_W64_OFFSET_ADD;
              X64_W64_SITE_OFFSET;
              X64_LEN_OUTPUT_PRE_OK; X64_LEN_OUT_JUMP_OK; X64_LEN_OUTPUT_ACCEPT_ARM;
              x64_output_pre_ok; x64_output_resource_pre;
              x64_out_compare_resource; x64_out_branch_resource; x64_out_test_status;
              x64_out_branch_tagged; x64_out_format_ok; x64_out_value_arg;
              x64_out_format_arg; x64_out_clear_ok; x64_out_call_ok;
              x64_out_format_resource; x64_out_call_resource;
              LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_out_compare_resource; GSYM x64_out_branch_resource;
              GSYM x64_out_test_status; GSYM x64_out_branch_tagged;
              GSYM x64_out_format_ok; GSYM x64_out_value_arg;
              GSYM x64_out_format_arg; GSYM x64_out_clear_ok;
              GSYM x64_out_call_ok; GSYM x64_out_format_resource;
              GSYM x64_out_call_resource] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_DECODE_COMPARE_RESOURCE = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_out_compare_resource tail) =
     SOME (XCmp (XReg RSI) (XImm (W64 1)), 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_compare_resource] THEN tail_decode_eval_tac);;

let X64_BRANCH_RESOURCE_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_out_branch_resource tail) =
     w64_add (w64_offset p 2) (W64 46)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_out_branch_resource; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_BRANCH_RESOURCE = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_out_branch_resource tail) =
     SOME (XJumpIf CE [], 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_branch_resource] THEN
  numeric_decode_eval_tac THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 116) (CONS (B8 46) tail)) =
     w64_add (w64_offset p 2) (W64 46)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_out_branch_resource; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_BRANCH_RESOURCE_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_NUM_TEST_STATUS_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_test_status tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_test_status] THEN out_num_none_tac);;

let X64_DECODE_EXTRA_TEST_STATUS = prove
 (`!tail. x64_decode_extra (APPEND x64_out_test_status tail) = SOME (XTestSelf RSI, 3)`,
  GEN_TAC THEN REWRITE_TAC[x64_out_test_status] THEN out_extra_eval_tac);;

let X64_BRANCH_TAGGED_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_out_branch_tagged tail) =
     w64_add (w64_offset p 2) (W64 58)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_out_branch_tagged; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_BRANCH_TAGGED = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_out_branch_tagged tail) =
     SOME (XJumpIf CNE [], 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_branch_tagged] THEN
  numeric_decode_eval_tac THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 117) (CONS (B8 58) tail)) =
     w64_add (w64_offset p 2) (W64 58)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_out_branch_tagged; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_BRANCH_TAGGED_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_NUM_FORMAT_RESOURCE_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_format_resource tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_format_resource] THEN out_num_none_tac);;

let X64_DECODE_EXTRA_FORMAT_RESOURCE = prove
 (`!tail.
     x64_decode_extra (APPEND x64_out_format_resource tail) =
     SOME (XLeaRip RDI (W64 (WORD64_MOD - 1488816)), 7)`,
  GEN_TAC THEN REWRITE_TAC[x64_out_format_resource] THEN
  out_extra_eval_tac THEN REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_DECODE_CALL_RESOURCE_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_out_call_resource tail) =
     w64_add (w64_offset p 5) (W64 1133741)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_out_call_resource; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_CALL_RESOURCE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_call_resource tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_out_call_resource; MAP; APPEND] THEN
  step_eval [x64_decode_at] THEN step_eval [x64_relative] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 232) (CONS (B8 173) (CONS (B8 76) (CONS (B8 17) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 1133741)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_out_call_resource; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_DECODE_CALL_RESOURCE_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_NUM_FORMAT_OK_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_format_ok tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_format_ok] THEN out_num_none_tac);;

let X64_DECODE_EXTRA_FORMAT_OK = prove
 (`!tail.
     x64_decode_extra (APPEND x64_out_format_ok tail) =
     SOME (XLeaRip RAX (W64 (WORD64_MOD - 1495132)), 7)`,
  GEN_TAC THEN REWRITE_TAC[x64_out_format_ok] THEN
  out_extra_eval_tac THEN REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_DECODE_VALUE_ARG = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_out_value_arg tail) =
     SOME (XMov64 (XReg RSI) (XRM (XReg RDI)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_value_arg] THEN numeric_decode_eval_tac);;

let X64_DECODE_FORMAT_ARG = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_out_format_arg tail) =
     SOME (XMov64 (XReg RDI) (XRM (XReg RAX)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_format_arg] THEN numeric_decode_eval_tac);;

let X64_DECODE_CALL_OK_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_out_call_ok tail) =
     w64_add (w64_offset p 5) (W64 1133598)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_out_call_ok; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_CALL_OK = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_call_ok tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_out_call_ok; MAP; APPEND] THEN
  step_eval [x64_decode_at] THEN step_eval [x64_relative] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 232) (CONS (B8 30) (CONS (B8 76) (CONS (B8 17) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 1133598)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_out_call_ok; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_DECODE_CALL_OK_TARGET));
    REWRITE_TAC[]]);;

(* Reusable RIP-relative negative-displacement addition lemma *)
let X64_W64_SITE_SUB = prove
 (`!a disp target bias.
     target + disp = a /\ disp <= WORD64_MOD ==>
     w64_add (W64 (a + bias)) (W64 (WORD64_MOD - disp)) = W64 (target + bias)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[W64_ADD_W64; W64_EQ_IFF; U64_W64] THEN
  SUBGOAL_THEN `(a + bias) + (WORD64_MOD - disp) = WORD64_MOD + (target + bias)` SUBST1_TAC THENL
   [EXPAND_TAC "a" THEN
    SUBGOAL_THEN `((target + disp) + bias) + (WORD64_MOD - disp) =
                  ((WORD64_MOD - disp) + disp) + (target + bias)` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[MOD_ADD_SELF_L]]);;

let x64_compared_rsi1 = new_definition
 `x64_compared_rsi1 (d:x64_data) =
    x64_set_flags d (x64_sub_flags (x64_regs d RSI) (W64 1) (w64_sub (x64_regs d RSI) (W64 1)))`;;

let X64_OUTPUT_DISPATCH_RESOURCE = prove
 (`!bias d Q.
     x64_output_loaded (x64_dmem d) bias /\
     Q (MK_x64_state (x64_compared_rsi1 d)
          (if x64_regs d RSI = W64 1 then W64 (1499879 + bias) else W64 (1499833 + bias))) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1499827 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_OUTPUT_PRE_OK_SLICES (ASSUME `x64_output_loaded (x64_dmem d) bias`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  (* Step 1: CMP RSI, 1 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN
    `?rest. x64_current_bytes (x64_dmem d) (W64 (1499827 + bias)) 15 =
            APPEND x64_out_compare_resource rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_compare_resource; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_COMPARE_RESOURCE; x64_interp_all; x64_read_op_all;
                  X64_READ_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_compared_rsi1] THEN
  (* Step 2: JE +46 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN
    `?rest2. x64_current_bytes (x64_dmem (x64_compared_rsi1 d)) (W64 (1499831 + bias)) 15 =
             APPEND x64_out_branch_resource rest2`
    (X_CHOOSE_THEN `rest2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN
    REWRITE_TAC[x64_compared_rsi1; X64_DMEM_SET_FLAGS] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_branch_resource; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_BRANCH_RESOURCE; x64_interp_all; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_BRANCH_RESOURCE_TARGET; X64_W64_SITE_OFFSET; W64_ADD_W64] THEN
  SUBGOAL_THEN `x64_test_cond CE (x64_stat (x64_compared_rsi1 d)) <=> x64_regs d RSI = W64 1`
    SUBST1_TAC THENL
   [REWRITE_TAC[x64_compared_rsi1; x64_set_flags; x64_stat; x64_test_cond; x64_sub_flags;
                x64_flags_from_result; fl_zf; W64_SUB_ZERO_IFF];
    ALL_TAC] THEN
  SUBGOAL_THEN `1499831 + 2 = 1499833` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1499833 + bias) + 46 = 1499879 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1499833 + bias) + 46 = (1499833 + 46) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC X64_TERMINATES_BASE THEN
  UNDISCH_TAC
    `(Q:x64_state->bool)
       (MK_x64_state (x64_compared_rsi1 d)
          (if x64_regs d RSI = W64 1 then W64 (1499879 + bias) else W64 (1499833 + bias)))` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

let X64_OUTPUT_DISPATCH_OTHER = prove
 (`!bias d Q.
     x64_output_loaded (x64_dmem d) bias /\
     (!af. Q (MK_x64_state
                (x64_set_flags d (x64_flags_from_result (x64_regs d RSI) F af F))
                (if x64_regs d RSI = W64 0 then W64 (1499838 + bias) else W64 (1499896 + bias)))) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1499833 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_OUTPUT_PRE_OK_SLICES (ASSUME `x64_output_loaded (x64_dmem d) bias`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))) THEN
  (* Step 1: TEST RSI, RSI *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN
    `?rest. x64_current_bytes (x64_dmem d) (W64 (1499833 + bias)) 15 =
            APPEND x64_out_test_status rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_test_status; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_TEST_STATUS_NONE; X64_DECODE_EXTRA_TEST_STATUS;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af:bool` THEN
  (* Step 2: JNE +58 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN
    `?rest2. x64_current_bytes
               (x64_dmem (x64_set_flags d (x64_flags_from_result (x64_regs d RSI) F af F)))
               (W64 (1499836 + bias)) 15 =
             APPEND x64_out_branch_tagged rest2`
    (X_CHOOSE_THEN `rest2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN REWRITE_TAC[X64_DMEM_SET_FLAGS] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_branch_tagged; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_BRANCH_TAGGED; x64_interp_all; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_BRANCH_TAGGED_TARGET; X64_W64_SITE_OFFSET; W64_ADD_W64] THEN
  SUBGOAL_THEN
    `x64_test_cond CNE
       (x64_stat (x64_set_flags d (x64_flags_from_result (x64_regs d RSI) F af F))) <=>
     ~(x64_regs d RSI = W64 0)` SUBST1_TAC THENL
   [REWRITE_TAC[x64_set_flags; x64_stat; x64_test_cond; x64_flags_from_result; fl_zf;
                W64_EQ_IFF; U64_W64; MOD_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `1499836 + 2 = 1499838` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1499838 + bias) + 58 = 1499896 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1499838 + bias) + 58 = (1499838 + 58) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  ASM_CASES_TAC `x64_regs d RSI = W64 0` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `af:bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN ACCEPT_TAC);;

let X64_OUTPUT_RESOURCE_CALL = prove
 (`!bias d slotOld Q.
     x64_output_loaded (x64_dmem d) bias /\
     x64_regs d RSI = W64 1 /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     Q (MK_x64_state
          (x64_call_state
             (x64_set_reg (x64_compared_rsi1 d) RDI (W64 (11070 + bias)))
             (W64 (1499891 + bias)))
          (W64 (2633632 + bias))) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1499827 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_OUTPUT_PRE_OK_SLICES (ASSUME `x64_output_loaded (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\s. s = MK_x64_state (x64_compared_rsi1 d) (W64 (1499879 + bias))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_OUTPUT_DISPATCH_RESOURCE THEN
    BETA_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s:x64_state` THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
  (* Step 3: LEA RDI, [RIP - 1488816] -> RDI = W64 (11070 + bias) *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN
    `?rest. x64_current_bytes (x64_dmem (x64_compared_rsi1 d)) (W64 (1499879 + bias)) 15 =
            APPEND x64_out_format_resource rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN
    REWRITE_TAC[x64_compared_rsi1; X64_DMEM_SET_FLAGS] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_format_resource; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_FORMAT_RESOURCE_NONE; X64_DECODE_EXTRA_FORMAT_RESOURCE;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN
    `w64_add (W64 (1499886 + bias)) (W64 (WORD64_MOD - 1488816)) = W64 (11070 + bias)`
    SUBST1_TAC THENL
   [MATCH_MP_TAC X64_W64_SITE_SUB THEN REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  (* Step 4: CALL puts@PLT -> PC = 2633632 + bias, ret PC = 1499891 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN
    `?rest2. x64_current_bytes
               (x64_dmem (x64_set_reg (x64_compared_rsi1 d) RDI (W64 (11070 + bias))))
               (W64 (1499886 + bias)) 15 =
             APPEND x64_out_call_resource rest2`
    (X_CHOOSE_THEN `rest2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN
    REWRITE_TAC[X64_DMEM_SET_REG; x64_compared_rsi1; X64_DMEM_SET_FLAGS] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_call_resource; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_CALL_RESOURCE; x64_interp_all; x64_write_mem_all;
                  X64_DECODE_CALL_RESOURCE_TARGET; X64_W64_SITE_OFFSET; W64_ADD_W64;
                  LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16";
              x64_compared_rsi1; X64_DMEM_SET_FLAGS; X64_REGS_SET_FLAGS] THEN
  SUBGOAL_THEN `w64_sub (x64_regs d RSP) (W64 8) = x64_call_sp d` SUBST1_TAC THENL
   [REWRITE_TAC[x64_call_sp]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `1499886 + 5 = 1499891` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1499891 + bias) + 1133741 = 2633632 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1499891 + bias) + 1133741 = (1499891 + 1133741) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN
  UNDISCH_TAC
    `(Q:x64_state->bool)
       (MK_x64_state
          (x64_call_state
             (x64_set_reg (x64_compared_rsi1 d) RDI (W64 (11070 + bias)))
             (W64 (1499891 + bias)))
          (W64 (2633632 + bias)))` THEN
  ASM_REWRITE_TAC[x64_call_state; x64_call_sp; X64_DMEM_SET_REG; X64_REGS_SET_REG;
                  distinctness "reg16"; x64_compared_rsi1; X64_DMEM_SET_FLAGS;
                  X64_REGS_SET_FLAGS] THEN
  DISCH_THEN ACCEPT_TAC);;

let X64_OUTPUT_OK_CALL = prove
 (`!bias d slotOld Q.
     x64_output_loaded (x64_dmem d) bias /\
     x64_regs d RSI = W64 0 /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     (!out.
        x64_regs out RDI = W64 (4713 + bias) /\
        x64_regs out RSI = x64_regs d RDI /\
        x64_regs out RAX = W64 0 /\
        x64_regs out RSP = x64_call_sp d /\
        x64_dmem out = x64_store 8 (x64_dmem d) (x64_call_sp d) (U64 (W64 (1499858 + bias))) ==>
        Q (MK_x64_state out (W64 (2633456 + bias)))) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1499827 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_OUTPUT_PRE_OK_SLICES (ASSUME `x64_output_loaded (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(W64 0 = W64 1)` ASSUME_TAC THENL
   [REWRITE_TAC[W64_EQ_IFF; U64_W64; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  (* Steps 1-2: CMP RSI, 1 + JE +46 (not taken) -> 1499833 + bias *)
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\s. s = MK_x64_state (x64_compared_rsi1 d) (W64 (1499833 + bias))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_OUTPUT_DISPATCH_RESOURCE THEN BETA_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s1:x64_state` THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
  (* Steps 3-4: TEST RSI, RSI + JNE +58 (not taken) -> 1499838 + bias *)
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\s. ?af1. s = MK_x64_state
      (x64_set_flags (x64_compared_rsi1 d) (x64_flags_from_result (W64 0) F af1 F))
      (W64 (1499838 + bias))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_OUTPUT_DISPATCH_OTHER THEN
    CONJ_TAC THENL
     [REWRITE_TAC[x64_compared_rsi1; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `af1:bool` THEN BETA_TAC THEN
      SUBGOAL_THEN `x64_regs (x64_compared_rsi1 d) RSI = x64_regs d RSI` SUBST1_TAC THENL
       [REWRITE_TAC[x64_compared_rsi1; X64_REGS_SET_FLAGS]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `af1:bool` THEN REFL_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `s2:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (X_CHOOSE_THEN `af1:bool` SUBST1_TAC) THEN
  ABBREV_TAC `d1 = x64_set_flags (x64_compared_rsi1 d) (x64_flags_from_result (W64 0) F af1 F)` THEN
  SUBGOAL_THEN `x64_dmem d1 = x64_dmem d /\ x64_regs d1 RDI = x64_regs d RDI /\
                x64_regs d1 RSP = x64_regs d RSP`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
   [EXPAND_TAC "d1" THEN REWRITE_TAC[x64_compared_rsi1; X64_DMEM_SET_FLAGS; X64_REGS_SET_FLAGS];
    ALL_TAC] THEN
  (* Step 5: LEA RAX, [RIP - 1495132] -> RAX = 4713 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN
    `?r5. x64_current_bytes (x64_dmem d1) (W64 (1499838 + bias)) 15 = APPEND x64_out_format_ok r5`
    (X_CHOOSE_THEN `r5:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[x64_out_format_ok; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_FORMAT_OK_NONE; X64_DECODE_EXTRA_FORMAT_OK;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN
    `w64_add (W64 (1499845 + bias)) (W64 (WORD64_MOD - 1495132)) = W64 (4713 + bias)`
    SUBST1_TAC THENL
   [MATCH_MP_TAC X64_W64_SITE_SUB THEN REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ABBREV_TAC `d2 = x64_set_reg d1 RAX (W64 (4713 + bias))` THEN
  (* Step 6: MOV RSI, RDI *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  MATCH_MP_TAC X64_NUMERIC_MOVE_STEP THEN
  MAP_EVERY EXISTS_TAC [`x64_out_value_arg`; `RSI`; `RDI`] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC (SPEC `W64 (1499845 + bias)` X64_DECODE_VALUE_ARG);
    EXPAND_TAC "d2" THEN REWRITE_TAC[X64_DMEM_SET_REG] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[x64_out_value_arg; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[X64_W64_SITE_OFFSET] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ABBREV_TAC `d3 = x64_set_reg d2 RSI (x64_regs d2 RDI)` THEN
  (* Step 7: MOV RDI, RAX *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  MATCH_MP_TAC X64_NUMERIC_MOVE_STEP THEN
  MAP_EVERY EXISTS_TAC [`x64_out_format_arg`; `RDI`; `RAX`] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC (SPEC `W64 (1499848 + bias)` X64_DECODE_FORMAT_ARG);
    EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN REWRITE_TAC[X64_DMEM_SET_REG] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[x64_out_format_arg; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[X64_W64_SITE_OFFSET] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ABBREV_TAC `d4 = x64_set_reg d3 RDI (x64_regs d3 RAX)` THEN
  (* Step 8: XOR EAX, EAX *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN
    `?r8. x64_current_bytes (x64_dmem d4) (W64 (1499851 + bias)) 15 = APPEND x64_out_clear_accept r8`
    (X_CHOOSE_THEN `r8:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d4" THEN EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN
      REWRITE_TAC[X64_DMEM_SET_REG; x64_out_clear_accept] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC (ASSUME `x64_bytes_at (x64_dmem d) (W64 (1499851 + bias)) x64_out_clear_ok`) THEN
      REWRITE_TAC[x64_out_clear_ok] THEN DISCH_THEN ACCEPT_TAC;
      REWRITE_TAC[x64_out_clear_accept; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_CLEAR_ACCEPT_NONE; X64_DECODE_EXTRA_CLEAR_ACCEPT;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af2:bool` THEN
  ABBREV_TAC `d5 = x64_narrow_result d4 RAX 0 af2` THEN
  (* Step 9: CALL printf@PLT -> PC = 2633456 + bias, ret PC = 1499858 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN
    `?r9. x64_current_bytes (x64_dmem d5) (W64 (1499853 + bias)) 15 = APPEND x64_out_call_ok r9`
    (X_CHOOSE_THEN `r9:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d5" THEN EXPAND_TAC "d4" THEN EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN
      REWRITE_TAC[x64_narrow_result; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[x64_out_call_ok; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_CALL_OK; x64_interp_all; x64_write_mem_all;
                  X64_DECODE_CALL_OK_TARGET; X64_W64_SITE_OFFSET; W64_ADD_W64;
                  X64_DMEM_SET_REG; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `x64_dmem d5 = x64_dmem d /\ x64_regs d5 RSP = x64_regs d RSP`
    (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
   [EXPAND_TAC "d5" THEN EXPAND_TAC "d4" THEN EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN
    REWRITE_TAC[x64_narrow_result; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS;
                X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `w64_sub (x64_regs d RSP) (W64 8) = x64_call_sp d` SUBST1_TAC THENL
   [REWRITE_TAC[x64_call_sp]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `1499853 + 5 = 1499858` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1499858 + bias) + 1133598 = 2633456 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1499858 + bias) + 1133598 = (1499858 + 1133598) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[X64_DMEM_SET_REG; x64_set_mem; x64_dmem; x64_regs; X64_REGS_SET_REG;
              distinctness "reg16"] THEN
  EXPAND_TAC "d5" THEN EXPAND_TAC "d4" THEN EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN
  REWRITE_TAC[x64_narrow_result; X64_REGS_SET_REG; X64_REGS_SET_FLAGS;
              X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS; distinctness "reg16"] THEN
  ASM_REWRITE_TAC[]);;

let X64_OUTPUT_TAGGED_ENTRY = prove
 (`!bias d Q.
     x64_output_loaded (x64_dmem d) bias /\
     ~(x64_regs d RSI = W64 1) /\
     ~(x64_regs d RSI = W64 0) /\
     (!af. Q (MK_x64_state
                (x64_set_flags (x64_compared_rsi1 d)
                   (x64_flags_from_result (x64_regs d RSI) F af F))
                (W64 (1499896 + bias)))) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1499827 + bias)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\s. s = MK_x64_state (x64_compared_rsi1 d) (W64 (1499833 + bias))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_OUTPUT_DISPATCH_RESOURCE THEN BETA_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `s:x64_state` THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC X64_OUTPUT_DISPATCH_OTHER THEN
    CONJ_TAC THENL
     [REWRITE_TAC[x64_compared_rsi1; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `af:bool` THEN
      SUBGOAL_THEN `x64_regs (x64_compared_rsi1 d) RSI = x64_regs d RSI` SUBST1_TAC THENL
       [REWRITE_TAC[x64_compared_rsi1; X64_REGS_SET_FLAGS]; ALL_TAC] THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: PLT Dispatch & Full ELF64-to-Libc Execution (`X64PLTDispatch.v`)  *)
(* ------------------------------------------------------------------------- *)
let X64_W64_SUB_8 = prove
 (`!sp. w64_sub (W64 (sp + 8)) (W64 8) = W64 sp`,
  GEN_TAC THEN REWRITE_TAC[w64_sub; W64_EQ_IFF; U64_W64] THEN
  SUBGOAL_THEN `8 MOD WORD64_MOD = 8` SUBST1_TAC THENL
   [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[MOD_ADD_MOD_L] THEN
  SUBGOAL_THEN `(sp + 8) + (WORD64_MOD - 8) = WORD64_MOD + sp` SUBST1_TAC THENL
   [SUBGOAL_THEN `(sp + 8) + (WORD64_MOD - 8) = ((WORD64_MOD - 8) + 8) + sp` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SUB_ADD THEN
      REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV];
    REWRITE_TAC[MOD_ADD_SELF_L]]);;

let X64_PLT_ACCEPT_TO_LIBC = prove
 (`!bias value d sp slotOld Q.
     x64_output_loaded (x64_dmem d) bias /\
     x64_plt_loaded bias value (x64_dmem d) /\
     x64_regs d RSP = W64 (sp + 8) /\
     2642696 + bias <= sp /\
     sp + 8 < WORD64_MOD /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     Q (MK_x64_state
          (x64_call_state (x64_set_reg d RDI (W64 (10639 + bias))) (W64 (1499875 + bias)))
          (value 2642560)) ==>
     x64_terminates x64_plt_step Q (MK_x64_state d (W64 (1499863 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC
    `\s. s = MK_x64_state
               (x64_call_state (x64_set_reg d RDI (W64 (10639 + bias))) (W64 (1499875 + bias)))
               (W64 (2633632 + bias))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_PLT_TERMINATES_LIFT_OUTPUT THEN
    MATCH_MP_TAC X64_OUTPUT_ACCEPT_CALL THEN
    EXISTS_TAC `slotOld:num` THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    BETA_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `s:x64_state` THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_PLT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_PLT_PUTS_STEP THEN EXISTS_TAC `value:num->word64` THEN CONJ_TAC THENL
   [REWRITE_TAC[x64_call_state; x64_call_sp; X64_DMEM_SET_REG; x64_set_mem; x64_dmem;
                X64_REGS_SET_REG; distinctness "reg16"] THEN
    ASM_REWRITE_TAC[X64_W64_SUB_8] THEN
    MATCH_MP_TAC X64_STORE_PRESERVES_PLT_LOADED THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_PLT_RESOURCE_TO_LIBC = prove
 (`!bias value d sp slotOld Q.
     x64_output_loaded (x64_dmem d) bias /\
     x64_plt_loaded bias value (x64_dmem d) /\
     x64_regs d RSI = W64 1 /\
     x64_regs d RSP = W64 (sp + 8) /\
     2642696 + bias <= sp /\
     sp + 8 < WORD64_MOD /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     Q (MK_x64_state
          (x64_call_state
             (x64_set_reg (x64_compared_rsi1 d) RDI (W64 (11070 + bias)))
             (W64 (1499891 + bias)))
          (value 2642560)) ==>
     x64_terminates x64_plt_step Q (MK_x64_state d (W64 (1499827 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC
    `\s. s = MK_x64_state
               (x64_call_state
                  (x64_set_reg (x64_compared_rsi1 d) RDI (W64 (11070 + bias)))
                  (W64 (1499891 + bias)))
               (W64 (2633632 + bias))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_PLT_TERMINATES_LIFT_OUTPUT THEN
    MATCH_MP_TAC X64_OUTPUT_RESOURCE_CALL THEN
    EXISTS_TAC `slotOld:num` THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    BETA_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `s:x64_state` THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_PLT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_PLT_PUTS_STEP THEN EXISTS_TAC `value:num->word64` THEN CONJ_TAC THENL
   [REWRITE_TAC[x64_call_state; x64_call_sp; X64_DMEM_SET_REG; x64_set_mem; x64_dmem;
                X64_REGS_SET_REG; distinctness "reg16"; x64_compared_rsi1;
                X64_DMEM_SET_FLAGS; X64_REGS_SET_FLAGS] THEN
    ASM_REWRITE_TAC[X64_W64_SUB_8] THEN
    MATCH_MP_TAC X64_STORE_PRESERVES_PLT_LOADED THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_PLT_OK_TO_LIBC = prove
 (`!bias value d sp slotOld Q.
     x64_output_loaded (x64_dmem d) bias /\
     x64_plt_loaded bias value (x64_dmem d) /\
     x64_regs d RSI = W64 0 /\
     x64_regs d RSP = W64 (sp + 8) /\
     2642696 + bias <= sp /\
     sp + 8 < WORD64_MOD /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     (!out.
        x64_regs out RDI = W64 (4713 + bias) /\
        x64_regs out RSI = x64_regs d RDI /\
        x64_regs out RAX = W64 0 /\
        x64_regs out RSP = x64_call_sp d /\
        x64_dmem out = x64_store 8 (x64_dmem d) (x64_call_sp d) (U64 (W64 (1499858 + bias))) ==>
        Q (MK_x64_state out (value 2642472))) ==>
     x64_terminates x64_plt_step Q (MK_x64_state d (W64 (1499827 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC
    `\s. ?out.
       s = MK_x64_state out (W64 (2633456 + bias)) /\
       x64_regs out RDI = W64 (4713 + bias) /\
       x64_regs out RSI = x64_regs d RDI /\
       x64_regs out RAX = W64 0 /\
       x64_regs out RSP = x64_call_sp d /\
       x64_dmem out = x64_store 8 (x64_dmem d) (x64_call_sp d) (U64 (W64 (1499858 + bias)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_PLT_TERMINATES_LIFT_OUTPUT THEN
    MATCH_MP_TAC X64_OUTPUT_OK_CALL THEN
    EXISTS_TAC `slotOld:num` THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `out:x64_data` THEN DISCH_TAC THEN BETA_TAC THEN
    EXISTS_TAC `out:x64_data` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (X_CHOOSE_THEN `out:x64_data`
    (CONJUNCTS_THEN2 SUBST1_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_PLT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_PLT_PRINTF_STEP THEN EXISTS_TAC `value:num->word64` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[x64_call_sp; X64_W64_SUB_8] THEN
    MATCH_MP_TAC X64_STORE_PRESERVES_PLT_LOADED THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let elf_plt_output_file = new_definition
 `elf_plt_output_file (f:elf_file) (text:byte8 list) (gap:byte8 list) <=>
    elf_output_file f text gap /\ x64_plt_file f`;;

(* Full End-to-End ELF64-to-Resolved-Libc Capstone:
   Starting at `main`'s `CALL ca_start` (`1499044 + bias`), executes the
   relocated ELF64 checker, returns through `main`'s 10-instruction tail,
   passes `print_verdict`'s 5-instruction accept guard, sets `RDI = "accept"`
   (`10639 + bias`), executes `CALL puts@PLT` pushing return PC `1499875 + bias`,
   and executes the `FF 25 DA 22 00 00` PLT stub indirect JMP through the
   relocated GOT slot `2642560 + bias`, landing directly at resolved libc
   `puts` entry point `value 2642560`! *)
let X64_PINNED_ELF_MAIN_ACCEPT_LIBC_EXECUTION = prove
 (`!f text gap bias value old xs P Q d sp stackOld.
     elf_plt_output_file f text gap /\
     2642696 + bias <= sp /\
     sp + 384 < WORD64_MOD /\
     x64_sized_layout 1500476 xs /\
     x64_total_bytes xs <= 1132694 /\
     x64_closed_targets xs /\
     x64_decoded_rows x64_decode_at (x64_sized_labels 1500476 xs)
       (x64_text_image 1500476 text) 1500476 xs /\
     x64_dmem d = elf_install_image f bias elf_checker_relocations value old /\
     x64_regs d RSP = W64 (sp + 8) /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME stackOld /\
     (!x y.
        P x /\ x64_state_overlay (x64_text_image (1500476 + bias) text) x y ==>
        x64_pc y = x64_return_pc bias /\
        x64_regs (x64_machine y) RSP = W64 (sp + 8) /\
        x64_regs (x64_machine y) RAX = CHECKER_ACCEPT /\
        x64_regs (x64_machine y) RDX = W64 0 /\
        x64_bytes_at (x64_dmem (x64_machine y)) (x64_return_pc bias) (x64_entry_window gap) /\
        x64_output_loaded (x64_dmem (x64_machine y)) bias /\
        (?v0 v1 v2 v3 v4 v5.
           x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 336)) = SOME v0 /\
           x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 344)) = SOME v1 /\
           x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 352)) = SOME v2 /\
           x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 360)) = SOME v3 /\
           x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 368)) = SOME v4 /\
           x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 376)) = SOME v5) /\
        (!branch.
           x64_regs branch RDI = CHECKER_ACCEPT /\
           x64_regs branch RSI = W64 0 /\
           x64_regs branch RSP = W64 (sp + 376) ==>
           x64_output_loaded (x64_dmem branch) bias /\
           x64_plt_loaded bias value (x64_dmem branch) /\
           (?slotOld. x64_load 8 (x64_dmem branch) (x64_call_sp branch) = SOME slotOld) /\
           Q (MK_x64_state
                (x64_call_state (x64_set_reg branch RDI (W64 (10639 + bias)))
                   (W64 (1499875 + bias)))
                (value 2642560)))) /\
     x64_ev (x64_sized_exec (1500476 + bias) xs) P
       (MK_x64_state
          (x64_hidden (x64_text_image (1500476 + bias) text)
             (x64_call_state d (x64_return_pc bias)))
          (x64_start_pc bias)) ==>
     x64_terminates x64_plt_step Q (MK_x64_state d (x64_call_pc bias))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[elf_plt_output_file] (ASSUME `elf_plt_output_file f text gap`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `2642696 + bias <= sp + 368 /\ (sp + 368) + 8 < WORD64_MOD`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[LE_ADD];
      REWRITE_TAC[GSYM ADD_ASSOC] THEN
      SUBGOAL_THEN `368 + 8 = 376` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 384` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC
    `\s. ?branch.
       s = MK_x64_state
             (x64_call_state (x64_set_reg branch RDI (W64 (10639 + bias)))
                (W64 (1499875 + bias)))
             (W64 (2633632 + bias)) /\
       x64_regs branch RSP = W64 (sp + 376) /\
       x64_plt_loaded bias value (x64_dmem branch) /\
       Q (MK_x64_state
            (x64_call_state (x64_set_reg branch RDI (W64 (10639 + bias)))
               (W64 (1499875 + bias)))
            (value 2642560))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_PLT_TERMINATES_LIFT_OUTPUT THEN
    MATCH_MP_TAC X64_PINNED_ELF_MAIN_ACCEPT_PLT_EXECUTION THEN
    MAP_EVERY EXISTS_TAC
      [`f:elf_file`; `text:byte8 list`; `gap:byte8 list`; `value:num->word64`;
       `old:word64->byte8 option`; `xs:(x64_dir#num) list`; `P:x64_state->bool`;
       `sp:num`; `stackOld:num`] THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `x:x64_state` THEN X_GEN_TAC `y:x64_state` THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`x:x64_state`; `y:x64_state`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `branch:x64_data` THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `branch:x64_data`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    BETA_TAC THEN EXISTS_TAC `branch:x64_data` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (X_CHOOSE_THEN `branch:x64_data`
    (CONJUNCTS_THEN2 SUBST1_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_PLT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_PLT_PUTS_STEP THEN EXISTS_TAC `value:num->word64` THEN CONJ_TAC THENL
   [REWRITE_TAC[x64_call_state; x64_call_sp; X64_DMEM_SET_REG; x64_set_mem; x64_dmem;
                X64_REGS_SET_REG; distinctness "reg16"] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `W64 (sp + 376) = W64 ((sp + 368) + 8)` SUBST1_TAC THENL
     [AP_TERM_TAC THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    REWRITE_TAC[X64_W64_SUB_8] THEN
    MATCH_MP_TAC X64_STORE_PRESERVES_PLT_LOADED THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_numeric_output_plt_theorems =
 [ "X64_ELF_OUTPUT_SLOTS", X64_ELF_OUTPUT_SLOTS;
   "X64_ELF_RELOCATED_BYTE", X64_ELF_RELOCATED_BYTE;
   "X64_SHIFTED_BYTE", X64_SHIFTED_BYTE;
   "X64_ELF_RETAINED_SLOT", X64_ELF_RETAINED_SLOT;
   "X64_ELF_RETAINED_PLT_BYTES", X64_ELF_RETAINED_PLT_BYTES;
   "X64_ELF_LOAD_PLT", X64_ELF_LOAD_PLT;
   "X64_STORE_DISJOINT_BYTES_BELOW", X64_STORE_DISJOINT_BYTES_BELOW;
   "X64_LOAD_STORE_DISJOINT", X64_LOAD_STORE_DISJOINT;
   "X64_STORE_DISJOINT_LOAD8_BELOW", X64_STORE_DISJOINT_LOAD8_BELOW;
   "X64_STORE_PRESERVES_PLT_LOADED", X64_STORE_PRESERVES_PLT_LOADED;
   "X64_STORE_PRESERVES_OUTPUT_LOADED", X64_STORE_PRESERVES_OUTPUT_LOADED;
   "X64_PLT_STEP_MONO", X64_PLT_STEP_MONO;
   "X64_PLT_STEP_LIFT_OUTPUT", X64_PLT_STEP_LIFT_OUTPUT;
   "X64_PLT_TERMINATES_LIFT_OUTPUT", X64_PLT_TERMINATES_LIFT_OUTPUT;
   "X64_DECODE_NUM_PLT_PRINTF_NONE", X64_DECODE_NUM_PLT_PRINTF_NONE;
   "X64_DECODE_EXTRA_PLT_PRINTF_NONE", X64_DECODE_EXTRA_PLT_PRINTF_NONE;
   "X64_DECODE_INDIRECT_PRINTF", X64_DECODE_INDIRECT_PRINTF;
   "X64_DECODE_NUM_PLT_PUTS_NONE", X64_DECODE_NUM_PLT_PUTS_NONE;
   "X64_DECODE_EXTRA_PLT_PUTS_NONE", X64_DECODE_EXTRA_PLT_PUTS_NONE;
   "X64_DECODE_INDIRECT_PUTS", X64_DECODE_INDIRECT_PUTS;
   "X64_PLT_INDIRECT_STEP", X64_PLT_INDIRECT_STEP;
   "X64_PLT_PRINTF_STEP", X64_PLT_PRINTF_STEP;
   "X64_PLT_PUTS_STEP", X64_PLT_PUTS_STEP;
   "W64_SUB_ZERO_IFF", W64_SUB_ZERO_IFF;
   "X64_OUTPUT_PRE_OK_SLICES", X64_OUTPUT_PRE_OK_SLICES;
   "X64_DECODE_COMPARE_RESOURCE", X64_DECODE_COMPARE_RESOURCE;
   "X64_BRANCH_RESOURCE_TARGET", X64_BRANCH_RESOURCE_TARGET;
   "X64_DECODE_BRANCH_RESOURCE", X64_DECODE_BRANCH_RESOURCE;
   "X64_DECODE_NUM_TEST_STATUS_NONE", X64_DECODE_NUM_TEST_STATUS_NONE;
   "X64_DECODE_EXTRA_TEST_STATUS", X64_DECODE_EXTRA_TEST_STATUS;
   "X64_BRANCH_TAGGED_TARGET", X64_BRANCH_TAGGED_TARGET;
   "X64_DECODE_BRANCH_TAGGED", X64_DECODE_BRANCH_TAGGED;
   "X64_DECODE_NUM_FORMAT_RESOURCE_NONE", X64_DECODE_NUM_FORMAT_RESOURCE_NONE;
   "X64_DECODE_EXTRA_FORMAT_RESOURCE", X64_DECODE_EXTRA_FORMAT_RESOURCE;
   "X64_DECODE_CALL_RESOURCE_TARGET", X64_DECODE_CALL_RESOURCE_TARGET;
   "X64_DECODE_CALL_RESOURCE", X64_DECODE_CALL_RESOURCE;
   "X64_DECODE_NUM_FORMAT_OK_NONE", X64_DECODE_NUM_FORMAT_OK_NONE;
   "X64_DECODE_EXTRA_FORMAT_OK", X64_DECODE_EXTRA_FORMAT_OK;
   "X64_DECODE_VALUE_ARG", X64_DECODE_VALUE_ARG;
   "X64_DECODE_FORMAT_ARG", X64_DECODE_FORMAT_ARG;
   "X64_DECODE_CALL_OK_TARGET", X64_DECODE_CALL_OK_TARGET;
   "X64_DECODE_CALL_OK", X64_DECODE_CALL_OK;
   "X64_W64_SITE_SUB", X64_W64_SITE_SUB;
   "X64_OUTPUT_DISPATCH_RESOURCE", X64_OUTPUT_DISPATCH_RESOURCE;
   "X64_OUTPUT_DISPATCH_OTHER", X64_OUTPUT_DISPATCH_OTHER;
   "X64_OUTPUT_RESOURCE_CALL", X64_OUTPUT_RESOURCE_CALL;
   "X64_OUTPUT_OK_CALL", X64_OUTPUT_OK_CALL;
   "X64_OUTPUT_TAGGED_ENTRY", X64_OUTPUT_TAGGED_ENTRY;
   "X64_W64_SUB_8", X64_W64_SUB_8;
   "X64_PLT_ACCEPT_TO_LIBC", X64_PLT_ACCEPT_TO_LIBC;
   "X64_PLT_RESOURCE_TO_LIBC", X64_PLT_RESOURCE_TO_LIBC;
   "X64_PLT_OK_TO_LIBC", X64_PLT_OK_TO_LIBC;
   "X64_PINNED_ELF_MAIN_ACCEPT_LIBC_EXECUTION", X64_PINNED_ELF_MAIN_ACCEPT_LIBC_EXECUTION ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 numeric output PLT theorem: " ^ name);
      Printf.printf "[X64 NUMERIC OUTPUT PLT VERIFIED] %s\n%!" name)
    x64_numeric_output_plt_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_numeric_output_plt";;
