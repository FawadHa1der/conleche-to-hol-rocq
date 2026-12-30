(* ========================================================================= *)
(* x64_numeric_main_buffered_abi.ml: Faithful HOL Light port of              *)
(* `X64MainReadWitness.v`, `X64MainGrowWitness.v`, `X64MainJointFrame.v`     *)
(* (close/prefix extras), `X64MainJointStart.v`, `X64MainJointEnd.v`,        *)
(* `X64MainRegionInput.v`, `X64MainBufferedCall.v`, `X64MainStreamFrame.v`,  *)
(* `X64MainBufferedFrame.v`, `X64MainRegionFrame.v`, `X64MainEntryMemory.v`, *)
(* `X64MainBufferedABI.v`, `X64MainBufferedEntry.v`, `X64MainBufferedImage.v`*)
(* `X64MainStreamUpper.v`, `X64MainBufferedUpper.v`, `X64MainEntryUpper.v`,  *)
(* and `X64MainSavedEntry.v`.                                                *)
(*                                                                           *)
(* Composes the concrete fallback-to-close streaming read/realloc path       *)
(* (Module 56) with the concrete close-to-region-to-checker path             *)
(* (Modules 54-55), constructs concrete non-vacuous service models           *)
(* (`x64_stat_one`, `x64_malloc_two`, `x64_read_sample`, `x64_resize_sample`,*)
(* `x64_joint_close`, `x64_page_map`, `x64_redirect`), proves both lower     *)
(* (`x64_outside_input`) and upper (`x64_upper`) memory frame preservation   *)
(* across the entire trace, and delivers the grand end-to-end capstones:     *)
(*   - `X64_MAIN_FALLBACK_TO_CHECKER`                                        *)
(*   - `X64_MAIN_BUFFERED_ABI`                                               *)
(*   - `X64_MAIN_SAVED_ABI`                                                  *)
(*   - `X64_MAIN_SAVED_ABI_PAGE`                                             *)
(*   - `X64_MAIN_BUFFERED_IMAGE`                                             *)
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
open X64_trampoline_exit;;
open X64_call_hoare;;
open X64_memory_frames;;
open Agua_driver_guard;;
open Agua_checker_abi_result;;
open Agua_arena_pool;;
open X64_elf_sparse;;
open X64_code_overlay;;
open X64_loaded_execution;;
open X64_numeric_execution;;
open X64_sized_host;;
open X64_decode_checker;;
open X64_elf_checker_exec;;
open X64_elf_relocations;;
open X64_elf_main_call;;
open X64_numeric_output_return;;
open X64_numeric_output_plt;;
open X64_numeric_main_tail_elf;;
open X64_numeric_output_tagged;;
open X64_numeric_main_prologue;;
open X64_numeric_main_loops;;
open X64_numeric_main_argv_strtol;;
open X64_numeric_main_boot;;
open X64_numeric_main_fstat;;
open X64_numeric_main_map_close;;
open X64_numeric_main_region_setup;;
open X64_numeric_main_region_loop;;
open X64_numeric_main_read_loop;;

(* ------------------------------------------------------------------------- *)
(* Helper arithmetic & memory-frame lemmas                                   *)
(* ------------------------------------------------------------------------- *)
let X64_LEN_OUT_RETURN_ACCEPT = prove
 (`LENGTH x64_out_return_accept = 1`,
  REWRITE_TAC[x64_out_return_accept; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_RETURN_ACCEPT = prove
 (`!f bias value old.
     elf_file_at f 1495782 x64_out_return_accept /\ 2642696 + bias < WORD64_MOD ==>
     x64_bytes_at (elf_install_image f bias elf_checker_relocations value old)
       (W64 (1499878 + bias)) x64_out_return_accept`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `W64 (1499878 + bias) = W64 ((1495782 + 4096) + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    ASM_REWRITE_TAC[X64_LEN_OUT_RETURN_ACCEPT] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_ELF_EMBEDDED_CHECKER_TEXT = prove
 (`!f text bias value old.
     elf_file_at f 1496380 text /\ LENGTH text = 1132694 /\ 2642696 + bias < WORD64_MOD ==>
     x64_bytes_at (elf_install_image f bias elf_checker_relocations value old)
       (W64 (1500476 + bias)) text`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `W64 (1500476 + bias) = W64 ((1496380 + 4096) + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_STORE8_UNTOUCHED = prove
 (`!x y m v.
     x + 8 < WORD64_MOD /\ y < WORD64_MOD /\ (x + 8 <= y \/ y < x) ==>
     x64_store 8 m (W64 x) v (W64 y) = m (W64 y)`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_STORE_OUTSIDE THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  DISCH_THEN (fun heq ->
    MP_TAC (AP_TERM `U64` heq) THEN REWRITE_TAC[X64_W64_OFFSET_W64; U64_W64] THEN
    SUBGOAL_THEN `x + j < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `x + 8` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
    DISJ_CASES_TAC (ASSUME `x + 8 <= y \/ y < x`) THENL
     [SUBGOAL_THEN `x + j < y` MP_TAC THENL
       [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `x + 8` THEN
        ASM_REWRITE_TAC[LT_ADD_LCANCEL];
        ASM_REWRITE_TAC[LT_REFL]];
      SUBGOAL_THEN `y < x + j` MP_TAC THENL
       [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `x:num` THEN
        ASM_REWRITE_TAC[LE_ADD];
        ASM_REWRITE_TAC[LT_REFL]]]));;

let X64_ENSURE_UNTOUCHED = prove
 (`!x y m.
     x + 8 < WORD64_MOD /\ y < WORD64_MOD /\ (x + 8 <= y \/ y < x) ==>
     x64_ensure m x (W64 y) = m (W64 y)`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[x64_ensure] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `v:num` ASSUME_TAC)
    (ISPEC `x64_load 8 m (W64 x)` X64_OPTION_CASES) THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC X64_SEED_UNTOUCHED THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[]]);;

let X64_ENSURE_LOCAL_DISJOINT = prove
 (`!x y m.
     x + 8 < WORD64_MOD /\ y + 8 < WORD64_MOD /\ (x + 8 <= y \/ y + 8 <= x) ==>
     x64_load 8 (x64_ensure m x) (W64 y) = x64_load 8 m (W64 y)`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[x64_ensure] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `v:num` ASSUME_TAC)
    (ISPEC `x64_load 8 m (W64 x)` X64_OPTION_CASES) THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC X64_SEED_LOCAL_DISJOINT THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[]]);;

let X64_ENSURE_CLOSE_FRAME = prove
 (`!bias sp req x res.
     x64_stack_room bias sp /\
     sp + 8 <= x /\ x <= sp + 32 /\
     x64_regs req RSP = W64 sp /\
     x64_bytes_at (x64_dmem req) (W64 (1499878 + bias)) x64_out_return_accept ==>
     x64_close_frame bias sp req (x64_answer req (x64_ensure (x64_dmem req) x) res)
       (W64 (1499878 + bias))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_close_frame; x64_answer] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[x64_stack_room] (ASSUME `x64_stack_room bias sp`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM; X64_DMEM_SET_REG; X64_DMEM_SET_MEM;
              distinctness "reg16"] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[x64_ensure] THEN
    DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `v:num` ASSUME_TAC)
      (ISPEC `x64_load 8 (x64_dmem req) (W64 x)` X64_OPTION_CASES) THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC (SPECL [`bias:num`; `sp:num`; `req:x64_data`; `x:num`; `W64 0`; `res:word64`]
        X64_SEED_RET_FRAME) THEN
      REWRITE_TAC[x64_answer; X64_DMEM_SET_REG; X64_DMEM_SET_MEM; X64_REGS_SET_REG;
                  X64_REGS_SET_MEM; distinctness "reg16"] THEN
      DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp + 32` THEN
      ASM_REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[x64_ret_frame; X64_DMEM_SET_REG; X64_DMEM_SET_MEM;
                      X64_REGS_SET_REG; X64_REGS_SET_MEM; distinctness "reg16"]];
    MATCH_MP_TAC X64_ENSURE_LOCAL_DISJOINT THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 248` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(sp + 32) + 8` THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[LE_ADD_RCANCEL];
          REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
        FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 248` THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
        FIRST_ASSUM ACCEPT_TAC];
      DISJ1_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(sp + 32) + 8` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[LE_ADD_RCANCEL];
        REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV]]]);;

let X64_OUTSIDE_CALL = prove
 (`!sp ptr input i j.
     sp + 8 < WORD64_MOD /\ U64 ptr + LENGTH (input:byte8 list) < sp /\
     i < LENGTH input /\ j < 8 ==>
     ~(w64_offset ptr i = w64_offset (W64 sp) j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (AP_TERM `U64` (ASSUME `w64_offset ptr i = w64_offset (W64 sp) j`)) THEN
  REWRITE_TAC[w64_offset; X64_W64_OFFSET_W64; U64_W64] THEN
  SUBGOAL_THEN `U64 ptr + i < sp` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `U64 ptr + LENGTH (input:byte8 list)` THEN
    ASM_REWRITE_TAC[LT_ADD_LCANCEL];
    ALL_TAC] THEN
  SUBGOAL_THEN `sp + j < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 8` THEN
    ASM_REWRITE_TAC[LT_ADD_LCANCEL];
    ALL_TAC] THEN
  SUBGOAL_THEN `U64 ptr + i < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + j` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[LE_ADD];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `U64 ptr + i < sp + j` MP_TAC THENL
   [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[LE_ADD];
    ASM_REWRITE_TAC[LT_REFL]]);;

let X64_STACK_STORE_BYTES = prove
 (`!sp ptr input m v.
     sp + 8 < WORD64_MOD /\ U64 ptr + LENGTH input < sp /\
     x64_bytes_at m ptr input ==>
     x64_bytes_at (x64_store 8 m (W64 sp) v) ptr input`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_PREFIX_FRAME_BYTES THEN
  EXISTS_TAC `m:word64->byte8 option` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[x64_prefix_frame] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC X64_STORE_OUTSIDE THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  DISCH_THEN (fun heq ->
    MP_TAC (SPECL [`sp:num`; `ptr:word64`; `input:byte8 list`; `i:num`; `j:num`] X64_OUTSIDE_CALL) THEN
    ASM_REWRITE_TAC[SYM heq]));;

let X64_ENSURE_PREFIX_FRAME = prove
 (`!bias sp x m ptr input.
     x64_stack_room bias sp /\ sp <= x /\ x <= sp + 240 /\
     x64_located bias sp ptr input ==>
     x64_prefix_frame ptr input m (x64_ensure m x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_stack_room; x64_located; x64_prefix_frame] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[w64_offset] THEN
  MATCH_MP_TAC X64_ENSURE_UNTOUCHED THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 248` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `sp + 248 = (sp + 240) + 8` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[LE_ADD_RCANCEL]];
      FIRST_ASSUM ACCEPT_TAC];
    MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 248` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `U64 ptr + LENGTH (input:byte8 list)` THEN
        ASM_REWRITE_TAC[LT_ADD_LCANCEL];
        REWRITE_TAC[LE_ADD]];
      FIRST_ASSUM ACCEPT_TAC];
    DISJ2_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `U64 ptr + LENGTH (input:byte8 list)` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL];
      FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Part 1: `X64MainReadWitness.v` & `X64MainGrowWitness.v`                   *)
(* ------------------------------------------------------------------------- *)
let x64_inject = new_definition
 `x64_inject (m:word64->byte8 option) (dst:word64) (ys:byte8 list) (q:word64) : byte8 option =
    if U64 q < U64 dst then m q
    else if U64 q - U64 dst < LENGTH ys then SOME (EL (U64 q - U64 dst) ys)
    else m q`;;

let x64_filled = new_definition
 `x64_filled (d:x64_data) (ys:byte8 list) : x64_data =
    x64_set_reg (x64_set_mem d (x64_inject (x64_dmem d) (x64_regs d RSI) ys)) RAX (x64_used ys)`;;

let x64_arena = new_definition
 `x64_arena (bias:num) : word64 = W64 (2642696 + bias)`;;

let x64_rehome = new_definition
 `x64_rehome (bias:num) (req:x64_data) (xs:byte8 list) : x64_data =
    x64_set_reg (x64_set_mem req (x64_inject (x64_dmem req) (x64_arena bias) xs))
      RAX (x64_arena bias)`;;

let x64_read_sample = new_definition
 `x64_read_sample (bias:num) (input:byte8 list) (n:num) (ys:byte8 list)
                  (src:x64_state) (tgt:x64_state) <=>
    x64_pc src = W64 (2633392 + bias) /\
    (?prefix. LENGTH prefix = n /\
       ((ys = [] /\ input = prefix) \/
        (0 < LENGTH ys /\ ?tail. input = APPEND prefix (APPEND ys tail)))) /\
    LENGTH ys <= U64 (x64_regs (x64_machine src) RDX) /\
    tgt = MK_x64_state (x64_filled (x64_machine src) ys) (W64 (1499878 + bias))`;;

let x64_resize_sample = new_definition
 `x64_resize_sample (bias:num) (src:x64_state) (tgt:x64_state) <=>
    let req = x64_machine src in
    x64_pc src = W64 (2633424 + bias) /\
    (?xs. LENGTH xs = U64 (x64_regs req R14) /\
          U64 (x64_regs req RSI) = 2 * LENGTH xs /\
          x64_bytes_at (x64_dmem req) (x64_regs req RDI) xs /\
          tgt = MK_x64_state (x64_rehome bias req xs) (W64 (1499878 + bias)))`;;

let X64_INJECTED = prove
 (`!m dst ys.
     U64 dst + LENGTH ys <= WORD64_MOD ==>
     x64_bytes_at (x64_inject m dst ys) dst ys`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[X64_BYTES_AT_INDEX; x64_inject; w64_offset; U64_W64] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `U64 dst + i < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `U64 dst + LENGTH (ys:byte8 list)` THEN
    ASM_REWRITE_TAC[LT_ADD_LCANCEL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  SUBGOAL_THEN `~(U64 dst + i < U64 dst)` (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[NOT_LT; LE_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN `(U64 dst + i) - U64 dst = i` SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ADD_SYM] THEN REWRITE_TAC[ADD_SUB];
    ASM_REWRITE_TAC[]]);;

let X64_INJECT_OUTSIDE = prove
 (`!m dst ys q.
     U64 q < U64 dst \/ U64 dst + LENGTH ys <= U64 q ==>
     x64_inject m dst ys q = m q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_inject] THEN
  DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[];
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(U64 q - U64 dst < LENGTH (ys:byte8 list))` (fun h -> REWRITE_TAC[h]) THEN
    REWRITE_TAC[NOT_LT] THEN
    SUBGOAL_THEN `U64 dst <= U64 q` ASSUME_TAC THENL
     [UNDISCH_TAC `~(U64 q < U64 dst)` THEN REWRITE_TAC[NOT_LT] THEN DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `U64 dst + LENGTH (ys:byte8 list) <= U64 dst + (U64 q - U64 dst)` MP_TAC THENL
     [MP_TAC (SPECL [`U64 q`; `U64 dst`] SUB_ADD) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN (fun h ->
        SUBGOAL_THEN `U64 dst + (U64 q - U64 dst) = U64 q` SUBST1_TAC THENL
         [GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN ACCEPT_TAC h;
          FIRST_ASSUM ACCEPT_TAC]);
      REWRITE_TAC[LE_ADD_LCANCEL] THEN DISCH_THEN ACCEPT_TAC]]);;

let X64_ARENA_U64 = prove
 (`!bias sp. x64_stack_room bias sp ==> U64 (x64_arena bias) = 2642696 + bias`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_stack_room; x64_arena; U64_W64] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC MOD_LT THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp:num` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 248` THEN ASM_REWRITE_TAC[LE_ADD]]);;

let X64_SAMPLE_COPY = prove
 (`!bias sp jobs desc cap ptr xs ys sent.
     2642696 + bias <= U64 ptr /\
     x64_below sp ptr cap /\
     LENGTH xs <= U64 cap /\
     sp + 48 < WORD64_MOD /\
     x64_bytes_at (x64_dmem sent) (W64 (1499878 + bias)) x64_out_return_accept /\
     x64_prefix_read bias sp jobs desc cap ptr xs sent /\
     x64_regs sent RSI = w64_offset ptr (LENGTH xs) /\
     U64 (x64_regs sent RDX) = U64 cap - LENGTH xs /\
     LENGTH ys <= U64 (x64_regs sent RDX) ==>
     x64_copied bias sp ptr xs ys sent (x64_filled sent ys) (W64 (1499878 + bias))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[x64_prefix_read; x64_read_request]
    (ASSUME `x64_prefix_read bias sp jobs desc cap ptr xs sent`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[x64_below] (ASSUME `x64_below sp ptr cap`)) THEN DISCH_TAC THEN
  SUBGOAL_THEN `U64 ptr + LENGTH (xs:byte8 list) < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `U64 ptr + U64 cap` THEN
      ASM_REWRITE_TAC[LE_ADD_LCANCEL];
      MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN ASM_REWRITE_TAC[LE_ADD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `U64 (x64_regs sent RSI) = U64 ptr + LENGTH (xs:byte8 list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[w64_offset; U64_W64] THEN MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `U64 (x64_regs sent RSI) + LENGTH (ys:byte8 list) <= sp` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM ADD_ASSOC] THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `U64 ptr + U64 cap` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[LE_ADD_LCANCEL] THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH (xs:byte8 list) + (U64 cap - LENGTH xs)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[LE_ADD_LCANCEL] THEN
        REWRITE_TAC[GSYM (ASSUME `U64 (x64_regs sent RDX) = U64 cap - LENGTH (xs:byte8 list)`)] THEN
        FIRST_ASSUM ACCEPT_TAC;
        GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN
        MP_TAC (SPECL [`U64 cap`; `LENGTH (xs:byte8 list)`] SUB_ADD) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LE_REFL]];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a < 2642696 ==>
      x64_inject (x64_dmem sent) (x64_regs sent RSI) ys (W64 (a + bias)) =
      x64_dmem sent (W64 (a + bias))` ASSUME_TAC THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC X64_INJECT_OUTSIDE THEN DISJ1_TAC THEN
    ASM_REWRITE_TAC[U64_W64] THEN
    SUBGOAL_THEN `a + bias < U64 ptr` ASSUME_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN
      ASM_REWRITE_TAC[LT_ADD_RCANCEL];
      ALL_TAC] THEN
    SUBGOAL_THEN `a + bias < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `U64 ptr` THEN ASM_REWRITE_TAC[U64_LT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `U64 ptr` THEN
    ASM_REWRITE_TAC[LE_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < 48 ==>
      x64_inject (x64_dmem sent) (x64_regs sent RSI) ys (W64 (sp + i)) =
      x64_dmem sent (W64 (sp + i))` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC X64_INJECT_OUTSIDE THEN DISJ2_TAC THEN
    REWRITE_TAC[U64_W64] THEN
    SUBGOAL_THEN `sp + i < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 48` THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL];
      ALL_TAC] THEN
    SIMP_TAC[MOD_LT; ASSUME `sp + i < WORD64_MOD`] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp:num` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[LE_ADD]];
    ALL_TAC] THEN
  REWRITE_TAC[x64_copied; x64_read_frame; x64_close_frame; x64_ret_frame; x64_filled;
              X64_REGS_SET_REG; X64_REGS_SET_MEM; X64_DMEM_SET_REG; X64_DMEM_SET_MEM;
              distinctness "reg16"] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_out_return_accept; x64_bytes_at] THEN
    SUBGOAL_THEN `x64_inject (x64_dmem sent) (x64_regs sent RSI) ys (W64 (1499878 + bias)) =
                  x64_dmem sent (W64 (1499878 + bias))` SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN CONV_TAC NUM_REDUCE_CONV;
      MP_TAC (ASSUME `x64_bytes_at (x64_dmem sent) (W64 (1499878 + bias)) x64_out_return_accept`) THEN
      REWRITE_TAC[x64_out_return_accept; x64_bytes_at]];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[ASSUME `x64_regs sent RSP = W64 sp`; X64_W64_OFFSET_W64] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `8` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_LOAD_EXT THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[X64_W64_OFFSET_W64; GSYM ADD_ASSOC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `40 + j < 40 + 8` MP_TAC THENL
     [ASM_REWRITE_TAC[LT_ADD_LCANCEL]; CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN DISCH_THEN ACCEPT_TAC];
    REWRITE_TAC[x64_prefix_frame] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC X64_INJECT_OUTSIDE THEN DISJ1_TAC THEN
    ASM_REWRITE_TAC[w64_offset; U64_W64] THEN
    SUBGOAL_THEN `U64 ptr + i < U64 ptr + LENGTH (xs:byte8 list)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LT_ADD_LCANCEL]; ALL_TAC] THEN
    SUBGOAL_THEN `U64 ptr + i < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `U64 ptr + LENGTH (xs:byte8 list)` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT];
    MATCH_MP_TAC X64_INJECTED THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp:num` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LT_IMP_LE THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN
      ASM_REWRITE_TAC[LE_ADD]]]);;

let X64_READ_MODEL = prove
 (`!bias sp jobs desc input.
     sp + 48 < WORD64_MOD ==>
     x64_feeds (x64_read_sample bias input) bias sp jobs desc input /\
     x64_eof (x64_read_sample bias input) bias sp jobs desc input`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[x64_feeds] THEN REPEAT GEN_TAC THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC (REWRITE_RULE[x64_read_cursor; x64_grow_loaded]
      (ASSUME `x64_read_cursor bias sp jobs desc cap ptr xs sent`)) THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
    DISJ_CASES_THEN2 (fun he -> UNDISCH_TAC `~(pending:byte8 list = [])` THEN REWRITE_TAC[he])
      (X_CHOOSE_THEN `hd:byte8` (X_CHOOSE_THEN `tl:byte8 list` ASSUME_TAC))
      (ISPEC `pending:byte8 list` list_CASES) THEN
    SUBGOAL_THEN `1 <= U64 (x64_regs sent RDX)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ONE; LE_SUC_LT; SUB_LT]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`[hd:byte8]`; `tl:byte8 list`; `x64_filled sent [hd]`; `W64 (1499878 + bias)`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[APPEND];
      REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[LENGTH] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_delivered] THEN CONJ_TAC THENL
       [REWRITE_TAC[x64_read_sample; x64_pc; x64_machine] THEN REPEAT CONJ_TAC THENL
         [EXISTS_TAC `xs:byte8 list` THEN CONJ_TAC THENL [REFL_TAC; ALL_TAC] THEN
          DISJ2_TAC THEN CONJ_TAC THENL
           [REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
            EXISTS_TAC `tl:byte8 list` THEN ASM_REWRITE_TAC[APPEND]];
          REWRITE_TAC[LENGTH] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN FIRST_ASSUM ACCEPT_TAC];
        MATCH_MP_TAC X64_SAMPLE_COPY THEN
        EXISTS_TAC `jobs:word64` THEN EXISTS_TAC `desc:word64` THEN EXISTS_TAC `cap:word64` THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
         [MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[LENGTH] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN FIRST_ASSUM ACCEPT_TAC]]];
    REWRITE_TAC[x64_eof] THEN REPEAT GEN_TAC THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC (REWRITE_RULE[x64_read_cursor; x64_grow_loaded]
      (ASSUME `x64_read_cursor bias sp jobs desc cap ptr input sent`)) THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`x64_filled sent []`; `W64 (1499878 + bias)`] THEN
    REWRITE_TAC[x64_delivered] THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_read_sample; x64_pc; x64_machine; LENGTH; LE_0] THEN
      EXISTS_TAC `input:byte8 list` THEN REWRITE_TAC[];
      MATCH_MP_TAC X64_SAMPLE_COPY THEN
      EXISTS_TAC `jobs:word64` THEN EXISTS_TAC `desc:word64` THEN EXISTS_TAC `cap:word64` THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
       [MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[LENGTH; LE_0]]]]);;

let X64_RESIZE_MODEL = prove
 (`!bias sp jobs desc input.
     x64_stack_room bias sp /\
     2642696 + bias + 2 * LENGTH input <= sp ==>
     x64_grows (x64_resize_sample bias) bias sp jobs desc input`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[x64_stack_room] (ASSUME `x64_stack_room bias sp`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (SPECL [`bias:num`; `sp:num`] X64_ARENA_U64) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[x64_grows] THEN REPEAT GEN_TAC THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[x64_grow_loaded] (ASSUME `x64_grow_loaded (x64_dmem req) bias`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC (REWRITE_RULE[x64_reallocation] (ASSUME `x64_reallocation bias sp jobs desc cap ptr xs req`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `U64 (x64_arena bias) + (U64 cap + U64 cap) <= sp` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `2642696 + bias + 2 * LENGTH (input:byte8 list)` THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN
      SUBGOAL_THEN `U64 cap + U64 cap = 2 * LENGTH (xs:byte8 list)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[GSYM MULT_2];
        REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
        ASM_REWRITE_TAC[LENGTH_APPEND; LE_ADD]];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `U64 (x64_arena bias) + LENGTH (xs:byte8 list) <= sp` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `U64 (x64_arena bias) + (U64 cap + U64 cap)` THEN
    ASM_REWRITE_TAC[LE_ADD_LCANCEL; LE_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `sp + 48 < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 248` THEN
    ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a < 2642696 ==>
      x64_inject (x64_dmem req) (x64_arena bias) xs (W64 (a + bias)) =
      x64_dmem req (W64 (a + bias))` ASSUME_TAC THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC X64_INJECT_OUTSIDE THEN DISJ1_TAC THEN
    ASM_REWRITE_TAC[U64_W64] THEN
    SUBGOAL_THEN `a + bias < 2642696 + bias` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LT_ADD_RCANCEL]; ALL_TAC] THEN
    SUBGOAL_THEN `a + bias < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 248` THEN ASM_REWRITE_TAC[LE_ADD]]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < 48 ==>
      x64_inject (x64_dmem req) (x64_arena bias) xs (W64 (sp + i)) =
      x64_dmem req (W64 (sp + i))` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC X64_INJECT_OUTSIDE THEN DISJ2_TAC THEN
    REWRITE_TAC[U64_W64] THEN
    SUBGOAL_THEN `sp + i < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 48` THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL];
      ALL_TAC] THEN
    SIMP_TAC[MOD_LT; ASSUME `sp + i < WORD64_MOD`] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp:num` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[LE_ADD]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x64_rehome bias req xs`; `W64 (1499878 + bias)`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_resize_sample; LET_DEF; LET_END_DEF; x64_machine; x64_pc] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN EXISTS_TAC `xs:byte8 list` THEN
    ASM_REWRITE_TAC[GSYM MULT_2];
    REWRITE_TAC[x64_grow_frame; x64_ret_frame; x64_rehome;
                X64_REGS_SET_REG; X64_REGS_SET_MEM; X64_DMEM_SET_REG; X64_DMEM_SET_MEM;
                distinctness "reg16"] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x64_out_return_accept; x64_bytes_at] THEN
      SUBGOAL_THEN `x64_inject (x64_dmem req) (x64_arena bias) xs (W64 (1499878 + bias)) =
                    x64_dmem req (W64 (1499878 + bias))` SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN CONV_TAC NUM_REDUCE_CONV;
        MP_TAC (ASSUME `x64_bytes_at (x64_dmem req) (W64 (1499878 + bias)) x64_out_return_accept`) THEN
        REWRITE_TAC[x64_out_return_accept; x64_bytes_at]];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[ASSUME `x64_regs req RSP = W64 sp`; X64_W64_OFFSET_W64] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `8` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC X64_LOAD_EXT THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REWRITE_TAC[X64_W64_OFFSET_W64; GSYM ADD_ASSOC] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN `40 + j < 40 + 8` MP_TAC THENL
       [ASM_REWRITE_TAC[LT_ADD_LCANCEL]; CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN DISCH_THEN ACCEPT_TAC]];
    REWRITE_TAC[x64_grow_success; x64_below; x64_moved; x64_rehome;
                X64_REGS_SET_REG; X64_REGS_SET_MEM; X64_DMEM_SET_REG; X64_DMEM_SET_MEM] THEN
    REPEAT CONJ_TAC THENL
     [DISCH_THEN (fun heq ->
        MP_TAC (AP_TERM `U64` heq) THEN ASM_REWRITE_TAC[U64_W64] THEN
        SUBGOAL_THEN `0 MOD WORD64_MOD = 0` SUBST1_TAC THENL
         [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
          REWRITE_TAC[ADD_EQ_0] THEN CONV_TAC NUM_REDUCE_CONV]);
      SUBGOAL_THEN `U64 (w64_add cap cap) = U64 cap + U64 cap` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_DOUBLED_EXACT THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `x64_bytes_at (x64_inject (x64_dmem req) (x64_arena bias) xs) (x64_arena bias) xs` ASSUME_TAC THENL
       [MATCH_MP_TAC X64_INJECTED THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp:num` THEN
        CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC LT_IMP_LE THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 248` THEN
          ASM_REWRITE_TAC[LE_ADD]];
        ALL_TAC] THEN
      MP_TAC (REWRITE_RULE[X64_BYTES_AT_INDEX]
        (ASSUME `x64_bytes_at (x64_inject (x64_dmem req) (x64_arena bias) xs) (x64_arena bias) xs`)) THEN
      DISCH_THEN (fun h1 ->
        MP_TAC (REWRITE_RULE[X64_BYTES_AT_INDEX] (ASSUME `x64_bytes_at (x64_dmem req) ptr xs`)) THEN
        DISCH_THEN (fun h2 ->
          ASM_SIMP_TAC[h1; h2]))];
    REWRITE_TAC[x64_rehome; X64_REGS_SET_REG; X64_REGS_SET_MEM] THEN
    ASM_REWRITE_TAC[LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: `X64MainJointStart.v` & `X64MainJointEnd.v`                       *)
(* ------------------------------------------------------------------------- *)
let x64_stat_reply = new_definition
 `x64_stat_reply (sp:num) (req:x64_data) : x64_data =
    x64_answer req (x64_seed (x64_dmem req) (sp + 240) (W64 1)) (W64 0)`;;

let x64_stat_one = new_definition
 `x64_stat_one (bias:num) (sp:num) (src:x64_state) (tgt:x64_state) <=>
    x64_pc src = W64 (2633328 + bias) /\
    tgt = MK_x64_state (x64_stat_reply sp (x64_machine src)) (W64 (1499878 + bias))`;;

let x64_malloc_two = new_definition
 `x64_malloc_two (bias:num) (src:x64_state) (tgt:x64_state) <=>
    x64_pc src = W64 (2633376 + bias) /\
    U64 (x64_regs (x64_machine src) RDI) = 2 /\
    tgt = MK_x64_state (x64_set_reg (x64_machine src) RAX (x64_arena bias)) (W64 (1499878 + bias))`;;

let x64_joint_close = new_definition
 `x64_joint_close (bias:num) (sp:num) (src:x64_state) (tgt:x64_state) <=>
    x64_pc src = W64 (2633360 + bias) /\
    tgt = MK_x64_state (x64_answer (x64_machine src) (x64_ensure (x64_dmem (x64_machine src)) (sp + 16)) (W64 0))
            (W64 (1499878 + bias))`;;

let x64_page_ceil = new_definition
 `x64_page_ceil (x:num) : num = ((x + 4095) DIV 4096) * 4096`;;

let x64_near_page = new_definition
 `x64_near_page (bias:num) : num = x64_page_ceil (2642696 + bias)`;;

let x64_far_page = new_definition
 `x64_far_page (bias:num) (n:num) : num = x64_page_ceil (x64_near_page bias + x64_region_size + n)`;;

let x64_page_pick = new_definition
 `x64_page_pick (bias:num) (ptr:word64) (n:num) : num =
    if x64_near_page bias + x64_region_size <= U64 ptr then x64_near_page bias
    else x64_far_page bias n`;;

let x64_page_map = new_definition
 `x64_page_map (bias:num) (sp:num) (n:num) (src:x64_state) (tgt:x64_state) <=>
    let req = x64_machine src in
    let base = x64_page_pick bias (x64_regs req R15) n in
    x64_pc src = W64 (2633344 + bias) /\
    tgt = MK_x64_state (x64_answer req (x64_ensure (x64_dmem req) (sp + 8)) (W64 base))
            (W64 (1499878 + bias))`;;

let x64_redirect = new_definition
 `x64_redirect (bias:num) (src:x64_state) (tgt:x64_state) <=>
    x64_pc src = W64 (2633440 + bias) /\
    tgt = MK_x64_state (x64_machine src) (W64 (1499878 + bias))`;;

let x64_placed = new_definition
 `x64_placed (bias:num) (input:byte8 list) : num = x64_far_page bias (LENGTH input)`;;

let X64_PAGE_CEIL_BOUNDS = prove
 (`!x. x <= x64_page_ceil x /\ x64_page_ceil x <= x + 4095`,
  GEN_TAC THEN REWRITE_TAC[x64_page_ceil] THEN
  MP_TAC (SPECL [`x + 4095`; `4096`] DIVISION) THEN
  SUBGOAL_THEN `~(4096 = 0)` (fun h -> REWRITE_TAC[h]) THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC I [GSYM (SPECL [`x:num`; `(x + 4095) DIV 4096 * 4096`; `(x + 4095) MOD 4096`] LE_ADD_RCANCEL)] THEN
    REWRITE_TAC[GSYM (ASSUME `x + 4095 = (x + 4095) DIV 4096 * 4096 + (x + 4095) MOD 4096`); LE_ADD_LCANCEL] THEN
    REWRITE_TAC[GSYM LT_SUC_LE] THEN
    SUBGOAL_THEN `SUC 4095 = 4096` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC];
    GEN_REWRITE_TAC RAND_CONV [ASSUME `x + 4095 = (x + 4095) DIV 4096 * 4096 + (x + 4095) MOD 4096`] THEN
    REWRITE_TAC[LE_ADD]]);;

let X64_PAGE_CEIL_ALIGNED = prove
 (`!x. x64_page_ceil x MOD 4096 = 0`,
  GEN_TAC THEN REWRITE_TAC[x64_page_ceil] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MULT_SYM] THEN
  REWRITE_TAC[MOD_MULT]);;

let X64_PLACED_BOUNDS = prove
 (`!bias input.
     2642696 + bias + x64_region_size + LENGTH input <= x64_placed bias input /\
     x64_placed bias input <= 2642696 + bias + x64_region_size + LENGTH input + 8190`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_placed; x64_far_page; x64_near_page] THEN
  MP_TAC (SPEC `2642696 + bias` X64_PAGE_CEIL_BOUNDS) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (SPEC `x64_page_ceil (2642696 + bias) + x64_region_size + LENGTH (input:byte8 list)` X64_PAGE_CEIL_BOUNDS) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `x64_page_ceil (2642696 + bias) + x64_region_size + LENGTH (input:byte8 list)` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `2642696 + bias + x64_region_size + LENGTH (input:byte8 list) =
                    (2642696 + bias) + (x64_region_size + LENGTH input)` SUBST1_TAC THENL
       [REWRITE_TAC[ADD_ASSOC]; ASM_REWRITE_TAC[LE_ADD_RCANCEL]];
      FIRST_ASSUM ACCEPT_TAC];
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `(x64_page_ceil (2642696 + bias) + x64_region_size + LENGTH (input:byte8 list)) + 4095` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `(((2642696 + bias) + 4095) + x64_region_size + LENGTH (input:byte8 list)) + 4095` THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[LE_ADD_RCANCEL];
        SUBGOAL_THEN `(((2642696 + bias) + 4095) + x64_region_size + LENGTH (input:byte8 list)) + 4095 =
                      2642696 + bias + x64_region_size + LENGTH input + (4095 + 4095)` SUBST1_TAC THENL
         [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
          CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[LE_REFL]]]]]);;

let X64_PLACED_ALIGNED = prove
 (`!bias input. x64_placed bias input MOD 4096 = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_placed; x64_far_page; X64_PAGE_CEIL_ALIGNED]);;

let X64_ONE_REPORT = prove
 (`!bias sp mode path desc.
     x64_stack_room bias sp ==>
     x64_read_reports (x64_stat_one bias sp) bias sp mode path desc`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (REWRITE_RULE[x64_stack_room] (ASSUME `x64_stack_room bias sp`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[x64_read_reports] THEN X_GEN_TAC `stat:x64_data` THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[x64_second_request] (ASSUME `x64_second_request bias sp mode path desc stat`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`x64_stat_reply sp stat`; `W64 (1499878 + bias)`; `W64 1`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_stat_one; x64_pc; x64_machine];
    REWRITE_TAC[x64_buffer_frame; x64_stat_reply] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X64_SEED_RET_FRAME THEN EXISTS_TAC `sp:num` THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
       [REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[LE_REFL]];
      REWRITE_TAC[x64_answer; X64_REGS_SET_REG; X64_REGS_SET_MEM; X64_DMEM_SET_REG;
                  X64_DMEM_SET_MEM; distinctness "reg16"] THEN
      MATCH_MP_TAC X64_SEED_LOCAL_DISJOINT THEN REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN `(sp + 240) + 8 = sp + 248` SUBST1_TAC THENL
         [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
          FIRST_ASSUM ACCEPT_TAC];
        MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 248` THEN
        ASM_REWRITE_TAC[GSYM ADD_ASSOC; LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
        DISJ2_TAC THEN REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV]];
    REWRITE_TAC[x64_stat_reply; x64_answer; X64_DMEM_SET_REG; X64_DMEM_SET_MEM; X64_SEED_READ]]);;

let X64_REPORT_CAPACITY = prove
 (`!bias sp stat reply p size.
     x64_stat_one bias sp (MK_x64_state stat (W64 (2633328 + bias))) (MK_x64_state reply p) /\
     x64_load 8 (x64_dmem reply) (W64 (sp + 240)) = SOME (U64 size) ==>
     U64 (x64_wanted (x64_low_reg reply RAX) size) = 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_stat_one; x64_pc; x64_machine; injectivity "x64_state"] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) MP_TAC) THEN
  ASM_REWRITE_TAC[x64_stat_reply; x64_answer; X64_DMEM_SET_REG; X64_DMEM_SET_MEM; X64_SEED_READ;
                  injectivity "option"] THEN
  DISCH_THEN (fun heq ->
    SUBGOAL_THEN `size = W64 1` SUBST1_TAC THENL
     [REWRITE_TAC[W64_EQ_IFF] THEN CONV_TAC SYM_CONV THEN ACCEPT_TAC heq; ALL_TAC]) THEN
  REWRITE_TAC[x64_wanted; x64_low_reg; x64_lo32; x64_pos_signed64;
              X64_REGS_SET_REG; X64_REGS_SET_MEM; U64_W64; WORD64_MOD; WORD64_HALF] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[U64_W64; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_TWO_BUFFER = prove
 (`!bias sp mode path desc.
     x64_stack_room bias sp /\ 2642696 + bias + 2 <= sp ==>
     x64_read_buffers (x64_stat_one bias sp) (x64_malloc_two bias) bias sp mode path desc`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (SPECL [`bias:num`; `sp:num`] X64_ARENA_U64) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[x64_read_buffers] THEN REPEAT GEN_TAC THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (SPECL [`bias:num`; `sp:num`; `stat:x64_data`; `reply:x64_data`; `p:word64`; `size:word64`]
    X64_REPORT_CAPACITY) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC (REWRITE_RULE[x64_malloc_request]
    (ASSUME `x64_malloc_request bias sp mode path desc (x64_wanted (x64_low_reg reply RAX) size) req`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`x64_set_reg req RAX (x64_arena bias)`; `W64 (1499878 + bias)`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_malloc_two; x64_pc; x64_machine] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[x64_malloc_frame; x64_buffer_frame; x64_ret_frame;
                X64_REGS_SET_REG; X64_DMEM_SET_REG; distinctness "reg16"] THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[X64_REGS_SET_REG] THEN ASM_REWRITE_TAC[LE_REFL];
    REWRITE_TAC[x64_below; X64_REGS_SET_REG] THEN ASM_REWRITE_TAC[GSYM ADD_ASSOC]]);;

let X64_CLOSE_MODEL = prove
 (`!bias sp mode desc input.
     x64_stack_room bias sp ==>
     x64_read_closes (x64_joint_close bias sp) bias sp mode desc input`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[x64_read_closes] THEN REPEAT GEN_TAC THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[x64_close_at_call]
    (ASSUME `x64_close_at_call F bias sp mode desc (x64_used input) result out`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
    [`x64_answer out (x64_ensure (x64_dmem out) (sp + 16)) (W64 0)`; `W64 (1499878 + bias)`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_joint_close; x64_pc; x64_machine];
    MATCH_MP_TAC X64_ENSURE_CLOSE_FRAME THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[x64_answer; X64_DMEM_SET_REG; X64_DMEM_SET_MEM] THEN
    MATCH_MP_TAC X64_ENSURE_PREFIX_FRAME THEN EXISTS_TAC `bias:num` THEN EXISTS_TAC `sp:num` THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
     [REWRITE_TAC[LE_ADD]; REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
    REWRITE_TAC[x64_answer; X64_DMEM_SET_REG; X64_DMEM_SET_MEM; X64_ENSURE_READ]]);;

let x64_region_layout = new_definition
 `x64_region_layout (bias:num) (sp:num) (ptr:word64) (input:byte8 list) (base:num) <=>
    2642696 + bias <= base /\
    base + x64_region_size <= sp /\
    (base + x64_region_size <= U64 ptr \/ U64 ptr + LENGTH input <= base)`;;

let x64_maps = new_definition
 `x64_maps (mapper:x64_state->x64_state->bool) (bias:num) (sp:num) (mode:word64) (input:byte8 list) <=>
    !ptr req.
      x64_located bias sp ptr input /\
      x64_region_request bias sp mode (x64_used input) ptr req /\
      x64_bytes_at (x64_dmem req) ptr input /\
      x64_bytes_at (x64_dmem req) (W64 (1499878 + bias)) x64_out_return_accept ==>
      ?reply q base.
        mapper (MK_x64_state req (W64 (2633344 + bias))) (MK_x64_state reply q) /\
        x64_region_frame bias sp req reply q /\
        x64_regs reply RAX = W64 base /\
        x64_region_layout bias sp ptr input base /\
        x64_prefix_frame ptr input (x64_dmem req) (x64_dmem reply)`;;

let x64_hints = new_definition
 `x64_hints (advice:x64_state->x64_state->bool) (bias:num) (sp:num) (input:byte8 list) <=>
    !ptr base.
      x64_located bias sp ptr input /\ x64_region_layout bias sp ptr input base ==>
      x64_loop_returns advice bias base`;;

let X64_CHOOSE_PAGE = prove
 (`!bias sp ptr input.
     x64_placed bias input + x64_region_size <= sp ==>
     x64_region_layout bias sp ptr input (x64_page_pick bias ptr (LENGTH input))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_placed] THEN DISCH_TAC THEN
  MP_TAC (SPEC `2642696 + bias` X64_PAGE_CEIL_BOUNDS) THEN
  REWRITE_TAC[GSYM x64_near_page] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (SPEC `x64_near_page bias + x64_region_size + LENGTH (input:byte8 list)` X64_PAGE_CEIL_BOUNDS) THEN
  REWRITE_TAC[GSYM x64_far_page] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[x64_region_layout; x64_page_pick] THEN COND_CASES_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x64_far_page bias (LENGTH (input:byte8 list)) + x64_region_size` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[LE_ADD_RCANCEL] THEN MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC `x64_near_page bias + x64_region_size + LENGTH (input:byte8 list)` THEN
        ASM_REWRITE_TAC[LE_ADD];
        FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[]];
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x64_near_page bias` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC `x64_near_page bias + x64_region_size + LENGTH (input:byte8 list)` THEN
        ASM_REWRITE_TAC[LE_ADD]];
      FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `x64_near_page bias + x64_region_size + LENGTH (input:byte8 list)` THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN `x64_near_page bias + x64_region_size + LENGTH (input:byte8 list) =
                      (x64_near_page bias + x64_region_size) + LENGTH input` SUBST1_TAC THENL
         [REWRITE_TAC[ADD_ASSOC];
          REWRITE_TAC[LE_ADD_RCANCEL] THEN MATCH_MP_TAC LT_IMP_LE THEN
          UNDISCH_TAC `~(x64_near_page bias + x64_region_size <= U64 ptr)` THEN
          REWRITE_TAC[NOT_LE] THEN DISCH_THEN ACCEPT_TAC];
        FIRST_ASSUM ACCEPT_TAC]]]);;

let X64_PAGE_MAP_MODEL = prove
 (`!bias sp mode input.
     x64_stack_room bias sp /\ x64_placed bias input + x64_region_size <= sp ==>
     x64_maps (x64_page_map bias sp (LENGTH input)) bias sp mode input`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[x64_stack_room] (ASSUME `x64_stack_room bias sp`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[x64_maps] THEN REPEAT GEN_TAC THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[x64_region_request]
    (ASSUME `x64_region_request bias sp mode (x64_used input) ptr req`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `base = x64_page_pick bias ptr (LENGTH (input:byte8 list))` THEN
  MAP_EVERY EXISTS_TAC
    [`x64_answer req (x64_ensure (x64_dmem req) (sp + 8)) (W64 base)`;
     `W64 (1499878 + bias)`; `base:num`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_page_map; LET_DEF; LET_END_DEF; x64_pc; x64_machine] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[x64_region_frame] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC X64_ENSURE_CLOSE_FRAME THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
       [REWRITE_TAC[LE_REFL]; REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
      REWRITE_TAC[x64_answer; X64_DMEM_SET_REG; X64_DMEM_SET_MEM] THEN
      MATCH_MP_TAC X64_ENSURE_LOCAL_DISJOINT THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 248` THEN
        ASM_REWRITE_TAC[GSYM ADD_ASSOC; LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
        MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 248` THEN
        ASM_REWRITE_TAC[GSYM ADD_ASSOC; LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
        DISJ1_TAC THEN REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
      REWRITE_TAC[x64_answer; X64_DMEM_SET_REG; X64_DMEM_SET_MEM; X64_ENSURE_READ]];
    REWRITE_TAC[x64_answer; X64_REGS_SET_REG; X64_REGS_SET_MEM];
    EXPAND_TAC "base" THEN MATCH_MP_TAC X64_CHOOSE_PAGE THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_answer; X64_DMEM_SET_REG; X64_DMEM_SET_MEM] THEN
    MATCH_MP_TAC X64_ENSURE_PREFIX_FRAME THEN EXISTS_TAC `bias:num` THEN EXISTS_TAC `sp:num` THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
     [REWRITE_TAC[LE_ADD]; REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV]]);;

let X64_HINT_MODEL = prove
 (`!bias sp input. x64_hints (x64_redirect bias) bias sp input`,
  REWRITE_TAC[x64_hints; x64_loop_returns; x64_redirect; x64_loop_body_at] THEN
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`out:x64_data`; `W64 (1499878 + bias)`] THEN
  REWRITE_TAC[x64_pc; x64_machine; x64_nonvolatile] THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 3: `X64MainRegionInput.v` & `X64MainBufferedCall.v`                  *)
(* ------------------------------------------------------------------------- *)
let x64_region_code_all = new_definition
 `x64_region_code_all (m:word64->byte8 option) (bias:num) <=>
    x64_setup_at m bias /\
    x64_bytes_at m (W64 (1493438 + bias)) (x64_saved_word (W64 x64_region_size)) /\
    x64_region_code_loaded m bias`;;

let X64_REGION_CODE_ALL_FRAME = prove
 (`!bias m1 m2.
     x64_region_code_all m1 bias /\
     (!base_va zs. x64_bytes_at m1 (W64 (base_va + bias)) zs /\ base_va + LENGTH zs <= 2642696 ==>
       x64_bytes_at m2 (W64 (base_va + bias)) zs) ==>
     x64_region_code_all m2 bias`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_region_code_all; x64_region_code_loaded; x64_loop_body_at; x64_caller_loaded;
              x64_setup_at; x64_result_at; x64_entry_at; x64_advance_at; x64_hint_at;
              x64_select_at; x64_serial_at; x64_phase_a_at; x64_call_pc] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[X64_LEN_SETUP_TEXT; X64_LEN_SAVED_WORD; X64_LEN_RESULT_TEXT;
                  X64_LEN_ENTRY_TEXT; X64_LEN_UPDATE_TEXT; X64_LEN_HINT_TEXT;
                  X64_LEN_OUT_RETURN_ACCEPT; X64_LEN_SELECT_TEXT; X64_LEN_SERIAL_TEXT;
                  X64_LEN_PHASE_A_TEXT; x64_main_call; x64_main_disp; MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_REGION_CODE_ALL_RET_FRAME = prove
 (`!bias sent stop p.
     x64_region_code_all (x64_dmem sent) bias /\ x64_ret_frame bias sent stop p ==>
     x64_region_code_all (x64_dmem stop) bias`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_REGION_CODE_ALL_FRAME THEN
  EXISTS_TAC `x64_dmem sent` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_RET_FRAME_PRESERVES_BELOW THEN
  EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `p:word64` THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let x64_region_path = new_definition
 `x64_region_path (mapper:x64_state->x64_state->bool) (advice:x64_state->x64_state->bool)
                  (bias:num) (sp:num) (mode:word64) (ptr:word64) (input:byte8 list)
                  (closed:x64_data) (pc:word64) (P:num->x64_data->bool) <=>
    x64_terminates x64_caller_step
      (\u1. x64_pc u1 = W64 (2633344 + bias) /\
            x64_region_request bias sp mode (x64_used input) ptr (x64_machine u1) /\
            x64_dmem (x64_machine u1) = x64_region_stores bias sp (x64_dmem closed) /\
            x64_bytes_at (x64_dmem (x64_machine u1)) ptr input /\
            (?reply q base.
               mapper (MK_x64_state (x64_machine u1) (W64 (2633344 + bias))) (MK_x64_state reply q) /\
               x64_region_frame bias sp (x64_machine u1) reply q /\
               x64_regs reply RAX = W64 base /\
               x64_region_layout bias sp ptr input base /\
               x64_prefix_frame ptr input (x64_dmem (x64_machine u1)) (x64_dmem reply) /\
               x64_terminates x64_caller_step
                 (\u2. x64_pc u2 = W64 (1498752 + bias) /\
                       x64_loop_input sp mode (x64_used input) ptr (W64 base) (x64_machine u2) /\
                       x64_dmem (x64_machine u2) = x64_store 8 (x64_dmem reply) (W64 (sp + 8)) (U64 (W64 base)) /\
                       x64_bytes_at (x64_dmem (x64_machine u2)) ptr input /\
                       (?first final.
                          x64_terminates x64_caller_step
                            (\v. v = MK_x64_state first (W64 (2633440 + bias)))
                            (MK_x64_state (x64_machine u2) (W64 (1498752 + bias))) /\
                          x64_loop_visits advice bias base 180 0 (x64_machine u2) first final /\
                          x64_loop_kept (x64_machine u2) final /\
                          x64_bytes_at (x64_dmem final) ptr input /\
                          x64_issued_checker bias sp mode (x64_used input) ptr base final /\
                          P base final))
                 (MK_x64_state reply q)))
      (MK_x64_state closed pc)`;;

let X64_MAIN_REGION_FROM_BUFFER = prove
 (`!mapper advice bias sp mode desc ptr input out closed pc.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     x64_region_code_all (x64_dmem out) bias /\
     x64_located bias sp ptr input /\
     x64_bytes_at (x64_dmem closed) ptr input /\
     x64_close_at_call F bias sp mode desc (x64_used input) ptr out /\
     x64_close_frame bias sp out closed pc /\
     (?x. x64_load 8 (x64_dmem closed) (W64 (sp + 16)) = SOME x) /\
     x64_maps mapper bias sp mode input /\
     x64_hints advice bias sp input ==>
     x64_region_path mapper advice bias sp mode ptr input closed pc (\base final. T)`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[x64_located] (ASSUME `x64_located bias sp ptr input`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[x64_close_frame] (ASSUME `x64_close_frame bias sp out closed pc`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  SUBGOAL_THEN `x64_region_code_all (x64_dmem closed) bias` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_REGION_CODE_ALL_RET_FRAME THEN EXISTS_TAC `out:x64_data` THEN EXISTS_TAC `pc:word64` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `sp + 8 < WORD64_MOD /\ (sp + 8) + 8 < WORD64_MOD /\ (sp + 16) + 8 < WORD64_MOD`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN
    ASM_REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[x64_region_path] THEN
  MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
  EXISTS_TAC `\u1. x64_pc u1 = W64 (2633344 + bias) /\
                   x64_region_request bias sp mode (x64_used input) ptr (x64_machine u1) /\
                   x64_dmem (x64_machine u1) = x64_region_stores bias sp (x64_close_result_mem F bias (x64_dmem closed))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN REWRITE_TAC[x64_close_result_mem] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN `x64_bytes_at (x64_dmem (x64_machine u1)) ptr input` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[x64_region_stores] THEN
      MATCH_MP_TAC X64_STACK_STORE_BYTES THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC X64_STACK_STORE_BYTES THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[LE_ADD];
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_region_code_all (x64_dmem (x64_machine u1)) bias` ASSUME_TAC THENL
     [MATCH_MP_TAC X64_REGION_CODE_ALL_FRAME THEN EXISTS_TAC `x64_dmem closed` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[x64_region_stores] THEN
      MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[LE_ADD];
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_bytes_at (x64_dmem (x64_machine u1)) (W64 (1499878 + bias)) x64_out_return_accept` ASSUME_TAC THENL
     [MP_TAC (REWRITE_RULE[x64_region_code_all; x64_region_code_loaded; x64_loop_body_at]
        (ASSUME `x64_region_code_all (x64_dmem (x64_machine u1)) bias`)) THEN
      DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    MP_TAC (SPECL [`ptr:word64`; `x64_machine u1`]
      (REWRITE_RULE[x64_maps] (ASSUME `x64_maps mapper bias sp mode input`))) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN (X_CHOOSE_THEN `reply:x64_data` (X_CHOOSE_THEN `q:word64` (X_CHOOSE_THEN `base:num`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`reply:x64_data`; `q:word64`; `base:num`] THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    SUBGOAL_THEN `x64_region_fits base` ASSUME_TAC THENL
     [REWRITE_TAC[x64_region_fits] THEN
      MP_TAC (REWRITE_RULE[x64_region_layout] (ASSUME `x64_region_layout bias sp ptr input base`)) THEN
      DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
      MATCH_MP_TAC LT_IMP_LE THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp:num` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN ASM_REWRITE_TAC[LE_ADD]];
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_loop_returns advice bias base` ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`ptr:word64`; `base:num`]
        (REWRITE_RULE[x64_hints] (ASSUME `x64_hints advice bias sp input`))) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
    EXISTS_TAC `\u2. x64_pc u2 = W64 (1498752 + bias) /\
                     x64_loop_input sp mode (x64_used input) ptr (W64 base) (x64_machine u2) /\
                     x64_dmem (x64_machine u2) = x64_store 8 (x64_dmem reply) (W64 (sp + 8)) (U64 (W64 base)) /\
                     (?first final.
                        x64_terminates x64_caller_step
                          (\v. v = MK_x64_state first (W64 (2633440 + bias)))
                          (MK_x64_state (x64_machine u2) (W64 (1498752 + bias))) /\
                        x64_loop_visits advice bias base 180 0 (x64_machine u2) first final /\
                        x64_loop_kept (x64_machine u2) final /\
                        x64_issued_checker bias sp mode (x64_used input) ptr base final)` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `u2:x64_state` THEN BETA_TAC THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `first:x64_data` (X_CHOOSE_THEN `final:x64_data` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))))) THEN
      SUBGOAL_THEN `x64_bytes_at (x64_dmem (x64_machine u2)) ptr input` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC X64_STACK_STORE_BYTES THEN
        REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[LE_ADD];
          MATCH_MP_TAC X64_PREFIX_FRAME_BYTES THEN EXISTS_TAC `x64_dmem (x64_machine u1)` THEN
          CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN `x64_bytes_at (x64_dmem final) ptr input` ASSUME_TAC THENL
       [MATCH_MP_TAC X64_PREFIX_FRAME_BYTES THEN EXISTS_TAC `x64_dmem (x64_machine u2)` THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[x64_prefix_frame] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        MP_TAC (REWRITE_RULE[x64_loop_kept] (ASSUME `x64_loop_kept (x64_machine u2) final`)) THEN
        DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (fun hsame ->
          MATCH_MP_TAC hsame)))) THEN
        MP_TAC (REWRITE_RULE[x64_loop_input] (ASSUME `x64_loop_input sp mode (x64_used input) ptr (W64 base) (x64_machine u2)`)) THEN
        DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))) THEN
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC X64_OUTSIDE_CALL THEN EXISTS_TAC `input:byte8 list` THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      MAP_EVERY EXISTS_TAC [`first:x64_data`; `final:x64_data`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC X64_MAIN_REGION_TO_CHECKER THEN
      EXISTS_TAC `x64_machine u1` THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      MP_TAC (REWRITE_RULE[x64_region_code_all] (ASSUME `x64_region_code_all (x64_dmem (x64_machine u1)) bias`)) THEN
      DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    MATCH_MP_TAC X64_MAIN_REGION_FROM_CLOSE THEN
    MAP_EVERY EXISTS_TAC [`desc:word64`; `out:x64_data`] THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    MP_TAC (REWRITE_RULE[x64_region_code_all] (ASSUME `x64_region_code_all (x64_dmem out) bias`)) THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: Lower & Upper Frame Preservation (`X64MainStreamFrame.v`,         *)
(* `X64MainBufferedFrame.v`, `X64MainRegionFrame.v`, `X64MainStreamUpper.v`, *)
(* `X64MainBufferedUpper.v`, `X64MainEntryUpper.v`)                          *)
(* ------------------------------------------------------------------------- *)
let x64_outside_input = new_definition
 `x64_outside_input (bias:num) (sp:num) (input:byte8 list) (x:num) <=>
    x < sp /\ (x < 2642696 + bias \/ 2642696 + bias + LENGTH input <= x)`;;

let x64_upper = new_definition
 `x64_upper (sp:num) (x:num) <=> sp + 336 <= x /\ x < sp + 392`;;

let x64_stack_top = new_definition
 `x64_stack_top (sp:num) <=> sp + 392 < WORD64_MOD`;;

let x64_saved_words = new_definition
 `x64_saved_words (rs:reg16->word64) : byte8 list =
    APPEND (x64_saved_word (rs RBX))
      (APPEND (x64_saved_word (rs R12))
        (APPEND (x64_saved_word (rs R13))
          (APPEND (x64_saved_word (rs R14))
            (APPEND (x64_saved_word (rs R15)) (x64_saved_word (rs RBP))))))`;;

let X64_LEN_SAVED_WORDS = prove
 (`!rs. LENGTH (x64_saved_words rs) = 48`,
  GEN_TAC THEN REWRITE_TAC[x64_saved_words; LENGTH_APPEND; X64_LEN_SAVED_WORD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let x64_caller_words = new_definition
 `x64_caller_words (sp:num) (rs:reg16->word64) (target:word64) (m:word64->byte8 option) <=>
    x64_bytes_at m (W64 (sp + 336)) (x64_saved_words rs) /\
    x64_incoming_return sp m target`;;

let X64_LOCAL_OR_UPPER_STORE = prove
 (`!sp y x m v.
     x64_stack_top sp /\ sp <= y /\ y <= sp + 240 /\
     (x < sp \/ x64_upper sp x) ==>
     x64_store 8 m (W64 y) v (W64 x) = m (W64 x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_stack_top; x64_upper] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MATCH_MP_TAC X64_STORE8_UNTOUCHED THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 392` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(sp + 240) + 8` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[LE_ADD_RCANCEL];
        REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
      FIRST_ASSUM ACCEPT_TAC];
    DISJ_CASES_TAC (ASSUME `x < sp \/ sp + 336 <= x /\ x < sp + 392`) THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[LE_ADD];
        FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN ASM_REWRITE_TAC[]];
    DISJ_CASES_TAC (ASSUME `x < sp \/ sp + 336 <= x /\ x < sp + 392`) THENL
     [DISJ2_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ1_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp + 336` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(sp + 240) + 8` THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[LE_ADD_RCANCEL];
          REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
        ASM_REWRITE_TAC[]]]]);;

let X64_LOCAL_OR_UPPER_ENSURE = prove
 (`!sp y x m.
     x64_stack_top sp /\ sp <= y /\ y <= sp + 240 /\
     (x < sp \/ x64_upper sp x) ==>
     x64_ensure m y (W64 x) = m (W64 x)`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[x64_ensure] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `v:num` ASSUME_TAC)
    (ISPEC `x64_load 8 m (W64 y)` X64_OPTION_CASES) THENL
   [ASM_REWRITE_TAC[x64_seed] THEN MATCH_MP_TAC X64_LOCAL_OR_UPPER_STORE THEN
    EXISTS_TAC `sp:num` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[]]);;

let X64_DELIVERED_FRAME_UPPER = prove
 (`!bias sp jobs desc cap ptr xs sent input ys stop p x.
     x64_stack_room bias sp /\ x64_stack_top sp /\
     x64_read_cursor bias sp jobs desc cap ptr xs sent /\
     x64_delivered (x64_read_sample bias input) bias sp ptr xs ys sent stop p /\
     ptr = x64_arena bias /\
     (x64_outside_input bias sp input x \/ x64_upper sp x) ==>
     x64_dmem stop (W64 x) = x64_dmem sent (W64 x)`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[x64_stack_room] (ASSUME `x64_stack_room bias sp`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (SPECL [`bias:num`; `sp:num`] X64_ARENA_U64) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC (REWRITE_RULE[x64_read_cursor] (ASSUME `x64_read_cursor bias sp jobs desc cap ptr xs sent`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MP_TAC (MATCH_MP X64_READ_REQUEST_BOUNDS
    (CONJ (ASSUME `x64_prefix_read bias sp jobs desc cap ptr xs sent`) (ASSUME `LENGTH (xs:byte8 list) < U64 cap`))) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[x64_delivered; x64_read_sample; x64_pc; x64_machine; injectivity "x64_state"]
    (ASSUME `x64_delivered (x64_read_sample bias input) bias sp ptr xs ys sent stop p`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `pref:byte8 list` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))))
    (K ALL_TAC)) THEN
  REWRITE_TAC[x64_filled; X64_DMEM_SET_REG; X64_DMEM_SET_MEM] THEN
  MATCH_MP_TAC X64_INJECT_OUTSIDE THEN
  SUBGOAL_THEN `U64 (x64_regs sent RSI) = 2642696 + bias + LENGTH (xs:byte8 list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[w64_offset; U64_W64; GSYM ADD_ASSOC] THEN
    MATCH_MP_TAC MOD_LT THEN
    MP_TAC (REWRITE_RULE[x64_below] (ASSUME `x64_below sp ptr cap`)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(2642696 + bias) + U64 cap` THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 248` THEN ASM_REWRITE_TAC[LE_ADD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (xs:byte8 list) + LENGTH (ys:byte8 list) <= LENGTH (input:byte8 list)` ASSUME_TAC THENL
   [DISJ_CASES_THEN2 (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)
      (CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `tail:byte8 list` SUBST1_TAC))
      (ASSUME `ys:byte8 list = [] /\ input = pref \/ 0 < LENGTH ys /\ (?tail. input = APPEND pref (APPEND ys tail))`) THENL
     [ASM_REWRITE_TAC[LENGTH; ADD_CLAUSES; LE_REFL];
      ASM_REWRITE_TAC[LENGTH_APPEND; GSYM ADD_ASSOC; LE_ADD_LCANCEL; LE_ADD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x < WORD64_MOD` ASSUME_TAC THENL
   [MP_TAC (REWRITE_RULE[x64_stack_top] (ASSUME `x64_stack_top sp`)) THEN DISCH_TAC THEN
    DISJ_CASES_TAC (ASSUME `x64_outside_input bias sp input x \/ x64_upper sp x`) THENL
     [MP_TAC (REWRITE_RULE[x64_outside_input] (ASSUME `x64_outside_input bias sp input x`)) THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[LE_ADD];
        FIRST_ASSUM ACCEPT_TAC];
      MP_TAC (REWRITE_RULE[x64_upper] (ASSUME `x64_upper sp x`)) THEN
      DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC) THEN
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[U64_W64; MOD_LT] THEN
  DISJ_CASES_TAC (ASSUME `x64_outside_input bias sp input x \/ x64_upper sp x`) THENL
   [MP_TAC (REWRITE_RULE[x64_outside_input] (ASSUME `x64_outside_input bias sp input x`)) THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
     [DISJ1_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN
      ASM_REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL; LE_ADD];
      DISJ2_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696 + bias + LENGTH (input:byte8 list)` THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN `(2642696 + bias + LENGTH (xs:byte8 list)) + LENGTH (ys:byte8 list) =
                       2642696 + bias + (LENGTH xs + LENGTH ys)` SUBST1_TAC THENL
         [REWRITE_TAC[ADD_ASSOC];
          ASM_REWRITE_TAC[LE_ADD_LCANCEL]];
        FIRST_ASSUM ACCEPT_TAC]];
    DISJ2_TAC THEN
    MP_TAC (REWRITE_RULE[x64_upper] (ASSUME `x64_upper sp x`)) THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
     [MP_TAC (REWRITE_RULE[x64_below] (ASSUME `x64_below sp ptr cap`)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(2642696 + bias) + U64 cap` THEN CONJ_TAC THENL
       [SUBGOAL_THEN `(2642696 + bias + LENGTH (xs:byte8 list)) + LENGTH (ys:byte8 list) =
                       (2642696 + bias) + (LENGTH xs + LENGTH ys)` SUBST1_TAC THENL
         [REWRITE_TAC[ADD_ASSOC];
          REWRITE_TAC[LE_ADD_LCANCEL] THEN MATCH_MP_TAC LE_TRANS THEN
          EXISTS_TAC `LENGTH (xs:byte8 list) + (U64 cap - LENGTH xs)` THEN CONJ_TAC THENL
           [REWRITE_TAC[LE_ADD_LCANCEL] THEN
            REWRITE_TAC[GSYM (ASSUME `U64 (x64_regs sent RDX) = U64 cap - LENGTH (xs:byte8 list)`)] THEN
            FIRST_ASSUM ACCEPT_TAC;
            GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN
            MP_TAC (SPECL [`U64 cap`; `LENGTH (xs:byte8 list)`] SUB_ADD) THEN
            ANTS_TAC THENL [MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
                            DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LE_REFL]]]];
        FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp + 336` THEN ASM_REWRITE_TAC[LE_ADD]]]);;

let X64_STREAM_FRAME_AND_UPPER = prove
 (`!n bias sp jobs desc input cap ptr xs sent P.
     x64_stack_room bias sp /\ x64_stack_top sp /\
     ptr = x64_arena bias /\
     x64_stream_run n (x64_read_sample bias input) (x64_resize_sample bias)
       bias sp jobs desc input cap ptr xs sent P ==>
     x64_stream_run n (x64_read_sample bias input) (x64_resize_sample bias)
       bias sp jobs desc input cap ptr xs sent
       (\result out.
          P result out /\
          result = x64_arena bias /\
          (!x. x64_outside_input bias sp input x \/ x64_upper sp x ==>
               x64_dmem out (W64 x) = x64_dmem sent (W64 x)))`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THENL
   [(* Base case n = 0 *)
    UNDISCH_TAC `x64_stream_run 0 (x64_read_sample bias input) (x64_resize_sample bias) bias sp jobs desc input cap ptr xs sent P` THEN
    REWRITE_TAC[x64_stream_run] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `stop:x64_data` (X_CHOOSE_THEN `p:word64` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    MAP_EVERY EXISTS_TAC [`stop:x64_data`; `p:word64`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
    EXISTS_TAC `\u. x64_pc u = W64 (2633360 + bias) /\
                    x64_close_at_call F bias sp jobs desc (x64_used input) ptr (x64_machine u) /\
                    x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498697 + bias))) /\
                    x64_bytes_at (x64_dmem (x64_machine u)) ptr input /\
                    x64_located bias sp ptr input /\
                    P ptr (x64_machine u)` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN
      DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      X_GEN_TAC `x:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498697 + bias))) (W64 x) =
                    x64_dmem stop (W64 x)` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_LOCAL_OR_UPPER_STORE THEN EXISTS_TAC `sp:num` THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
         [REWRITE_TAC[LE_REFL]; REWRITE_TAC[LE_ADD];
          DISJ_CASES_TAC (ASSUME `x64_outside_input bias sp input x \/ x64_upper sp x`) THENL
           [DISJ1_TAC THEN MP_TAC (REWRITE_RULE[x64_outside_input] (ASSUME `x64_outside_input bias sp input x`)) THEN
            DISCH_THEN (ACCEPT_TAC o CONJUNCT1);
            DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
        MATCH_MP_TAC X64_DELIVERED_FRAME_UPPER THEN
        MAP_EVERY EXISTS_TAC [`bias:num`; `sp:num`; `jobs:word64`; `desc:word64`; `cap:word64`; `ptr:word64`; `input:byte8 list`; `input:byte8 list`; `[]:byte8 list`; `p:word64`] THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC];
    (* Step case SUC n *)
    UNDISCH_TAC `x64_stream_run (SUC n) (x64_read_sample bias input) (x64_resize_sample bias) bias sp jobs desc input cap ptr xs sent P` THEN
    ONCE_REWRITE_TAC[x64_stream_run] THEN
    DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
     [DISJ1_TAC THEN
      MP_TAC (REWRITE_RULE[x64_stream_run]
        (ASSUME `x64_stream_run 0 (x64_read_sample bias input) (x64_resize_sample bias) bias sp jobs desc input cap ptr xs sent P`)) THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `stop:x64_data` (X_CHOOSE_THEN `p:word64` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
      REWRITE_TAC[x64_stream_run] THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      MAP_EVERY EXISTS_TAC [`stop:x64_data`; `p:word64`] THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
      EXISTS_TAC `\u. x64_pc u = W64 (2633360 + bias) /\
                      x64_close_at_call F bias sp jobs desc (x64_used input) ptr (x64_machine u) /\
                      x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498697 + bias))) /\
                      x64_bytes_at (x64_dmem (x64_machine u)) ptr input /\
                      x64_located bias sp ptr input /\
                      P ptr (x64_machine u)` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN
        DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        X_GEN_TAC `x:num` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498697 + bias))) (W64 x) =
                      x64_dmem stop (W64 x)` SUBST1_TAC THENL
         [MATCH_MP_TAC X64_LOCAL_OR_UPPER_STORE THEN EXISTS_TAC `sp:num` THEN
          REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
           [REWRITE_TAC[LE_REFL]; REWRITE_TAC[LE_ADD];
            DISJ_CASES_TAC (ASSUME `x64_outside_input bias sp input x \/ x64_upper sp x`) THENL
             [DISJ1_TAC THEN MP_TAC (REWRITE_RULE[x64_outside_input] (ASSUME `x64_outside_input bias sp input x`)) THEN
              DISCH_THEN (ACCEPT_TAC o CONJUNCT1);
              DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
          MATCH_MP_TAC X64_DELIVERED_FRAME_UPPER THEN
          MAP_EVERY EXISTS_TAC [`bias:num`; `sp:num`; `jobs:word64`; `desc:word64`; `cap:word64`; `ptr:word64`; `input:byte8 list`; `input:byte8 list`; `[]:byte8 list`; `p:word64`] THEN
          REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        FIRST_ASSUM ACCEPT_TAC];
      (* Recursive chunk step *)
      DISJ2_TAC THEN
      MP_TAC (ASSUME `x64_read_cursor bias sp jobs desc cap ptr xs sent /\
         (?ys stop p.
            0 < LENGTH ys /\ LENGTH ys <= U64 (x64_regs sent RDX) /\
            x64_delivered (x64_read_sample bias input) bias sp ptr xs ys sent stop p /\
            (LENGTH (APPEND xs ys) < U64 cap /\
             x64_terminates x64_read_step
               (\u. x64_pc u = W64 (2633392 + bias) /\
                    x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                    x64_stream_run n (x64_read_sample bias input) (x64_resize_sample bias) bias sp jobs desc input cap ptr (APPEND xs ys) (x64_machine u) P)
               (MK_x64_state stop p) \/
             LENGTH (APPEND xs ys) = U64 cap /\
             x64_terminates x64_read_step
               (\u. x64_pc u = W64 (2633424 + bias) /\
                    x64_reallocation bias sp jobs desc cap ptr (APPEND xs ys) (x64_machine u) /\
                    x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498655 + bias))) /\
                    (?reply q.
                       x64_resize_sample bias (MK_x64_state (x64_machine u) (W64 (2633424 + bias))) (MK_x64_state reply q) /\
                       x64_grow_frame bias sp (x64_machine u) reply q /\
                       x64_grow_success sp cap (x64_machine u) reply /\
                       x64_terminates x64_read_step
                         (\v. x64_pc v = W64 (2633392 + bias) /\
                              x64_dmem (x64_machine v) = x64_store 8 (x64_dmem reply) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                              x64_stream_run n (x64_read_sample bias input) (x64_resize_sample bias) bias sp jobs desc input (w64_add cap cap) (x64_regs reply RAX) (APPEND xs ys) (x64_machine v) P)
                         (MK_x64_state reply q)))
               (MK_x64_state stop p)))`) THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `ys:byte8 list` (X_CHOOSE_THEN `stop:x64_data` (X_CHOOSE_THEN `p:word64`
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`ys:byte8 list`; `stop:x64_data`; `p:word64`] THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      SUBGOAL_THEN `!x. x64_outside_input bias sp input x \/ x64_upper sp x ==>
                        x64_dmem stop (W64 x) = x64_dmem sent (W64 x)` ASSUME_TAC THENL
       [X_GEN_TAC `x:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC X64_DELIVERED_FRAME_UPPER THEN
        MAP_EVERY EXISTS_TAC [`bias:num`; `sp:num`; `jobs:word64`; `desc:word64`; `cap:word64`; `ptr:word64`; `xs:byte8 list`; `input:byte8 list`; `ys:byte8 list`; `p:word64`] THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      FIRST_X_ASSUM (DISJ_CASES_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
       [(* Short-read continuation *)
        DISJ1_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
        EXISTS_TAC `\u. x64_pc u = W64 (2633392 + bias) /\
                        x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                        x64_stream_run n (x64_read_sample bias input) (x64_resize_sample bias) bias sp jobs desc input cap ptr (APPEND xs ys) (x64_machine u) P` THEN
        CONJ_TAC THENL
         [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN
          DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
          REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
          SUBGOAL_THEN `x64_stream_run n (x64_read_sample bias input) (x64_resize_sample bias) bias sp jobs desc input cap ptr (APPEND xs ys) (x64_machine u)
                          (\result out. P result out /\ result = x64_arena bias /\
                            (!x. x64_outside_input bias sp input x \/ x64_upper sp x ==>
                                 x64_dmem out (W64 x) = x64_dmem (x64_machine u) (W64 x)))` MP_TAC THENL
           [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          SUBGOAL_THEN `!x. x64_outside_input bias sp input x \/ x64_upper sp x ==>
                            x64_dmem (x64_machine u) (W64 x) = x64_dmem sent (W64 x)` ASSUME_TAC THENL
           [X_GEN_TAC `x:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498609 + bias))) (W64 x) =
                          x64_dmem stop (W64 x)` SUBST1_TAC THENL
             [MATCH_MP_TAC X64_LOCAL_OR_UPPER_STORE THEN EXISTS_TAC `sp:num` THEN
              REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
               [REWRITE_TAC[LE_REFL]; REWRITE_TAC[LE_ADD];
                DISJ_CASES_TAC (ASSUME `x64_outside_input bias sp input x \/ x64_upper sp x`) THENL
                 [DISJ1_TAC THEN MP_TAC (REWRITE_RULE[x64_outside_input] (ASSUME `x64_outside_input bias sp input x`)) THEN
                  DISCH_THEN (ACCEPT_TAC o CONJUNCT1);
                  DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
              FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
            ALL_TAC] THEN
          DISCH_THEN (fun h ->
            SUBGOAL_THEN `(\result out. P result out /\ result = x64_arena bias /\
                            (!x. x64_outside_input bias sp input x \/ x64_upper sp x ==>
                                 x64_dmem out (W64 x) = x64_dmem (x64_machine u) (W64 x))) =
                          (\result out. P result out /\ result = x64_arena bias /\
                            (!x. x64_outside_input bias sp input x \/ x64_upper sp x ==>
                                 x64_dmem out (W64 x) = x64_dmem sent (W64 x)))` (fun heq ->
              ACCEPT_TAC (REWRITE_RULE[heq] h)) THEN
            REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `res:word64` THEN X_GEN_TAC `out:x64_data` THEN
            AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
            X_GEN_TAC `x:num` THEN ASM_CASES_TAC `x64_outside_input bias sp input x \/ x64_upper sp x` THEN
            ASM_SIMP_TAC[]);
          FIRST_ASSUM ACCEPT_TAC];
        (* Resize continuation *)
        DISJ2_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
        EXISTS_TAC `\u. x64_pc u = W64 (2633424 + bias) /\
                        x64_reallocation bias sp jobs desc cap ptr (APPEND xs ys) (x64_machine u) /\
                        x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498655 + bias))) /\
                        (?reply q.
                           x64_resize_sample bias (MK_x64_state (x64_machine u) (W64 (2633424 + bias))) (MK_x64_state reply q) /\
                           x64_grow_frame bias sp (x64_machine u) reply q /\
                           x64_grow_success sp cap (x64_machine u) reply /\
                           x64_terminates x64_read_step
                             (\v. x64_pc v = W64 (2633392 + bias) /\
                                  x64_dmem (x64_machine v) = x64_store 8 (x64_dmem reply) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                                  x64_stream_run n (x64_read_sample bias input) (x64_resize_sample bias) bias sp jobs desc input (w64_add cap cap) (x64_regs reply RAX) (APPEND xs ys) (x64_machine v) P)
                             (MK_x64_state reply q))` THEN
        CONJ_TAC THENL
         [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN
          DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
            (X_CHOOSE_THEN `reply:x64_data` (X_CHOOSE_THEN `q:word64`
              (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))))) THEN
          REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
          MAP_EVERY EXISTS_TAC [`reply:x64_data`; `q:word64`] THEN
          REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
          MP_TAC (REWRITE_RULE[x64_resize_sample; LET_DEF; LET_END_DEF; x64_pc; x64_machine]
            (ASSUME `x64_resize_sample bias (MK_x64_state (x64_machine u) (W64 (2633424 + bias))) (MK_x64_state reply q)`)) THEN
          CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
          DISCH_THEN (X_CHOOSE_THEN `rz:byte8 list`
            (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
              (fun he -> MP_TAC (REWRITE_RULE[injectivity "x64_state"] he) THEN
                DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))))) THEN
          SUBGOAL_THEN `x64_regs reply RAX = x64_arena bias` ASSUME_TAC THENL
           [ASM_REWRITE_TAC[x64_rehome; X64_REGS_SET_REG; X64_REGS_SET_MEM]; ALL_TAC] THEN
          SUBGOAL_THEN `LENGTH (rz:byte8 list) <= LENGTH (input:byte8 list)` ASSUME_TAC THENL
           [MP_TAC (REWRITE_RULE[x64_reallocation] (ASSUME `x64_reallocation bias sp jobs desc cap ptr (APPEND xs ys) (x64_machine u)`)) THEN
            DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
            MP_TAC (REWRITE_RULE[x64_delivered; x64_read_sample]
              (ASSUME `x64_delivered (x64_read_sample bias input) bias sp ptr xs ys sent stop p`)) THEN
            DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
              (X_CHOOSE_THEN `pref:byte8 list` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) (K ALL_TAC))) (K ALL_TAC)) THEN
            SUBGOAL_THEN `LENGTH (rz:byte8 list) = LENGTH (APPEND (xs:byte8 list) ys)` SUBST1_TAC THENL
             [ASM_REWRITE_TAC[]; ALL_TAC] THEN
            DISJ_CASES_THEN2 (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)
              (CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `tail:byte8 list` SUBST1_TAC))
              (ASSUME `ys:byte8 list = [] /\ input = pref \/ 0 < LENGTH ys /\ (?tail. input = APPEND pref (APPEND ys tail))`) THENL
             [REWRITE_TAC[LENGTH_APPEND; LENGTH; ADD_CLAUSES; ASSUME `LENGTH (pref:byte8 list) = LENGTH (xs:byte8 list)`; LE_REFL];
              REWRITE_TAC[LENGTH_APPEND; ASSUME `LENGTH (pref:byte8 list) = LENGTH (xs:byte8 list)`; LE_ADD_LCANCEL; LE_ADD]];
            ALL_TAC] THEN
          SUBGOAL_THEN `!x. x64_outside_input bias sp input x \/ x64_upper sp x ==>
                            x64_dmem reply (W64 x) = x64_dmem sent (W64 x)` ASSUME_TAC THENL
           [X_GEN_TAC `x:num` THEN DISCH_TAC THEN
            REWRITE_TAC[ASSUME `reply = x64_rehome bias (x64_machine u) rz`; x64_rehome; X64_DMEM_SET_REG; X64_DMEM_SET_MEM] THEN
            SUBGOAL_THEN `x64_inject (x64_dmem (x64_machine u)) (x64_arena bias) rz (W64 x) =
                          x64_dmem (x64_machine u) (W64 x)` SUBST1_TAC THENL
             [MATCH_MP_TAC X64_INJECT_OUTSIDE THEN
              ASSUME_TAC (MATCH_MP X64_ARENA_U64 (ASSUME `x64_stack_room bias sp`)) THEN
              SUBGOAL_THEN `x < WORD64_MOD` ASSUME_TAC THENL
               [MP_TAC (REWRITE_RULE[x64_stack_top] (ASSUME `x64_stack_top sp`)) THEN DISCH_TAC THEN
                DISJ_CASES_TAC (ASSUME `x64_outside_input bias sp input x \/ x64_upper sp x`) THENL
                 [MP_TAC (REWRITE_RULE[x64_outside_input] (ASSUME `x64_outside_input bias sp input x`)) THEN
                  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
                  MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN CONJ_TAC THENL
                   [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[LE_ADD];
                    FIRST_ASSUM ACCEPT_TAC];
                  MP_TAC (REWRITE_RULE[x64_upper] (ASSUME `x64_upper sp x`)) THEN
                  DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC) THEN
                  MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
                ALL_TAC] THEN
              SIMP_TAC[U64_W64; MOD_LT; ASSUME `x < WORD64_MOD`; ASSUME `U64 (x64_arena bias) = 2642696 + bias`] THEN
              DISJ_CASES_TAC (ASSUME `x64_outside_input bias sp input x \/ x64_upper sp x`) THENL
               [MP_TAC (REWRITE_RULE[x64_outside_input] (ASSUME `x64_outside_input bias sp input x`)) THEN
                DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
                 [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISJ2_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696 + bias + LENGTH (input:byte8 list)` THEN
                  CONJ_TAC THENL
                   [REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN FIRST_ASSUM ACCEPT_TAC;
                    FIRST_ASSUM ACCEPT_TAC]];
                DISJ2_TAC THEN
                MP_TAC (REWRITE_RULE[x64_upper] (ASSUME `x64_upper sp x`)) THEN
                DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
                MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
                 [MP_TAC (REWRITE_RULE[x64_read_cursor; x64_below; ASSUME `ptr = x64_arena bias`; ASSUME `U64 (x64_arena bias) = 2642696 + bias`]
                    (ASSUME `x64_read_cursor bias sp jobs desc cap ptr xs sent`)) THEN
                  DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))) THEN
                  MP_TAC (REWRITE_RULE[x64_reallocation] (ASSUME `x64_reallocation bias sp jobs desc cap ptr (APPEND xs ys) (x64_machine u)`)) THEN
                  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
                  UNDISCH_TAC `(2642696 + bias) + U64 cap <= sp` THEN
                  REWRITE_TAC[GSYM (ASSUME `x64_regs (x64_machine u) R14 = cap`); GSYM (ASSUME `LENGTH (rz:byte8 list) = U64 (x64_regs (x64_machine u) R14)`)] THEN
                  DISCH_THEN ACCEPT_TAC;
                  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp + 336` THEN ASM_REWRITE_TAC[LE_ADD]]];
              ASM_REWRITE_TAC[] THEN
              SUBGOAL_THEN `x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498655 + bias))) (W64 x) =
                            x64_dmem stop (W64 x)` SUBST1_TAC THENL
               [MATCH_MP_TAC X64_LOCAL_OR_UPPER_STORE THEN EXISTS_TAC `sp:num` THEN
                REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
                 [REWRITE_TAC[LE_REFL]; REWRITE_TAC[LE_ADD];
                  DISJ_CASES_TAC (ASSUME `x64_outside_input bias sp input x \/ x64_upper sp x`) THENL
                   [DISJ1_TAC THEN MP_TAC (REWRITE_RULE[x64_outside_input] (ASSUME `x64_outside_input bias sp input x`)) THEN
                    DISCH_THEN (ACCEPT_TAC o CONJUNCT1);
                    DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
                FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
            ALL_TAC] THEN
          MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
          EXISTS_TAC `\v. x64_pc v = W64 (2633392 + bias) /\
                          x64_dmem (x64_machine v) = x64_store 8 (x64_dmem reply) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                          x64_stream_run n (x64_read_sample bias input) (x64_resize_sample bias) bias sp jobs desc input (w64_add cap cap) (x64_regs reply RAX) (APPEND xs ys) (x64_machine v) P` THEN
          CONJ_TAC THENL
           [X_GEN_TAC `v:x64_state` THEN BETA_TAC THEN
            DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
            REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
            SUBGOAL_THEN `x64_stream_run n (x64_read_sample bias input) (x64_resize_sample bias) bias sp jobs desc input (w64_add cap cap) (x64_regs reply RAX) (APPEND xs ys) (x64_machine v)
                            (\result out. P result out /\ result = x64_arena bias /\
                              (!x. x64_outside_input bias sp input x \/ x64_upper sp x ==>
                                   x64_dmem out (W64 x) = x64_dmem (x64_machine v) (W64 x)))` MP_TAC THENL
             [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
            SUBGOAL_THEN `!x. x64_outside_input bias sp input x \/ x64_upper sp x ==>
                              x64_dmem (x64_machine v) (W64 x) = x64_dmem sent (W64 x)` ASSUME_TAC THENL
             [X_GEN_TAC `x:num` THEN DISCH_TAC THEN
              REWRITE_TAC[ASSUME `x64_dmem (x64_machine v) = x64_store 8 (x64_dmem reply) (W64 sp) (U64 (W64 (1498609 + bias)))`] THEN
              SUBGOAL_THEN `x64_store 8 (x64_dmem reply) (W64 sp) (U64 (W64 (1498609 + bias))) (W64 x) =
                            x64_dmem reply (W64 x)` SUBST1_TAC THENL
               [MATCH_MP_TAC X64_LOCAL_OR_UPPER_STORE THEN EXISTS_TAC `sp:num` THEN
                REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
                 [REWRITE_TAC[LE_REFL]; REWRITE_TAC[LE_ADD];
                  DISJ_CASES_TAC (ASSUME `x64_outside_input bias sp input x \/ x64_upper sp x`) THENL
                   [DISJ1_TAC THEN MP_TAC (REWRITE_RULE[x64_outside_input] (ASSUME `x64_outside_input bias sp input x`)) THEN
                    DISCH_THEN (ACCEPT_TAC o CONJUNCT1);
                    DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
                FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
              ALL_TAC] THEN
            DISCH_THEN (fun h ->
              SUBGOAL_THEN `(\result out. P result out /\ result = x64_arena bias /\
                              (!x. x64_outside_input bias sp input x \/ x64_upper sp x ==>
                                   x64_dmem out (W64 x) = x64_dmem (x64_machine v) (W64 x))) =
                            (\result out. P result out /\ result = x64_arena bias /\
                              (!x. x64_outside_input bias sp input x \/ x64_upper sp x ==>
                                   x64_dmem out (W64 x) = x64_dmem sent (W64 x)))` (fun heq ->
                ACCEPT_TAC (REWRITE_RULE[heq] h)) THEN
              REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `res:word64` THEN X_GEN_TAC `out:x64_data` THEN
              AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
              X_GEN_TAC `x:num` THEN ASM_CASES_TAC `x64_outside_input bias sp input x \/ x64_upper sp x` THEN
              ASM_SIMP_TAC[]);
            FIRST_ASSUM ACCEPT_TAC];
          FIRST_ASSUM ACCEPT_TAC]]]]);;

let X64_BUFFERED_FRAME_AND_UPPER = prove
 (`!bias sp mode path desc input d.
     x64_stack_room bias sp /\ x64_stack_top sp /\
     x64_read_path (x64_stat_one bias sp) (x64_malloc_two bias)
       (x64_read_sample bias input) (x64_resize_sample bias) (x64_joint_close bias sp)
       bias sp mode path desc input d ==>
     x64_terminates x64_read_step
       (\u1. x64_pc u1 = W64 (2633328 + bias) /\
             (?reply p size.
                x64_terminates x64_read_step
                  (\u2. x64_pc u2 = W64 (2633376 + bias) /\
                        (?stop q.
                           x64_terminates x64_read_step
                             (\u3. x64_pc u3 = W64 (2633392 + bias) /\
                                   x64_stream_run (SUC (LENGTH input))
                                     (x64_read_sample bias input) (x64_resize_sample bias)
                                     bias sp mode desc input
                                     (x64_wanted (x64_low_reg reply RAX) size) (x64_regs stop RAX) []
                                     (x64_machine u3)
                                     (\result out.
                                        ?closed pc.
                                          x64_joint_close bias sp (MK_x64_state out (W64 (2633360 + bias))) (MK_x64_state closed pc) /\
                                          x64_close_frame bias sp out closed pc /\
                                          x64_bytes_at (x64_dmem closed) result input /\
                                          (?x. x64_load 8 (x64_dmem closed) (W64 (sp + 16)) = SOME x) /\
                                          result = x64_arena bias /\
                                          (!x. x64_outside_input bias sp input x \/ x64_upper sp x ==>
                                               x64_dmem closed (W64 x) = x64_dmem d (W64 x))))
                             (MK_x64_state stop q)))
                  (MK_x64_state reply p)))
       (MK_x64_state d (W64 (1498498 + bias)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_read_path] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
  EXISTS_TAC `\u1. x64_pc u1 = W64 (2633328 + bias) /\
                   x64_second_request bias sp mode path desc (x64_machine u1) /\
                   x64_dmem (x64_machine u1) = x64_store 8 (x64_dmem d) (W64 sp) (U64 (W64 (1498516 + bias))) /\
                   (?reply p size.
                      x64_stat_one bias sp (MK_x64_state (x64_machine u1) (W64 (2633328 + bias))) (MK_x64_state reply p) /\
                      x64_buffer_frame bias sp (x64_machine u1) reply p /\
                      x64_load 8 (x64_dmem reply) (W64 (sp + 240)) = SOME (U64 size) /\
                      x64_terminates x64_read_step
                        (\u2. x64_pc u2 = W64 (2633376 + bias) /\
                              x64_malloc_request bias sp mode path desc (x64_wanted (x64_low_reg reply RAX) size) (x64_machine u2) /\
                              x64_dmem (x64_machine u2) = x64_store 8 (x64_dmem reply) (W64 sp) (U64 (W64 (1498554 + bias))) /\
                              (?stop q.
                                 x64_malloc_two bias (MK_x64_state (x64_machine u2) (W64 (2633376 + bias))) (MK_x64_state stop q) /\
                                 x64_malloc_frame bias sp (x64_machine u2) stop q /\
                                 x64_terminates x64_read_step
                                   (\u3. x64_pc u3 = W64 (2633392 + bias) /\
                                         x64_first_read bias sp mode path desc (x64_wanted (x64_low_reg reply RAX) size) (x64_regs stop RAX) (x64_machine u3) /\
                                         x64_dmem (x64_machine u3) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                                         x64_stream_run (SUC (LENGTH input)) (x64_read_sample bias input) (x64_resize_sample bias)
                                           bias sp mode desc input (x64_wanted (x64_low_reg reply RAX) size) (x64_regs stop RAX) [] (x64_machine u3)
                                           (\result out.
                                              ?closed pc.
                                                x64_joint_close bias sp (MK_x64_state out (W64 (2633360 + bias))) (MK_x64_state closed pc) /\
                                                x64_close_frame bias sp out closed pc /\
                                                x64_prefix_frame result input (x64_dmem out) (x64_dmem closed) /\
                                                x64_bytes_at (x64_dmem closed) result input /\
                                                (?x. x64_load 8 (x64_dmem closed) (W64 (sp + 16)) = SOME x)))
                                   (MK_x64_state stop q)))
                        (MK_x64_state reply p))` THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `reply:x64_data` (X_CHOOSE_THEN `p:word64` (X_CHOOSE_THEN `size:word64`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`reply:x64_data`; `p:word64`; `size:word64`] THEN
  MP_TAC (REWRITE_RULE[x64_stat_one; x64_pc; x64_machine; injectivity "x64_state"]
    (ASSUME `x64_stat_one bias sp (MK_x64_state (x64_machine u1) (W64 (2633328 + bias))) (MK_x64_state reply p)`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
  EXISTS_TAC `\u2. x64_pc u2 = W64 (2633376 + bias) /\
                   x64_malloc_request bias sp mode path desc (x64_wanted (x64_low_reg reply RAX) size) (x64_machine u2) /\
                   x64_dmem (x64_machine u2) = x64_store 8 (x64_dmem reply) (W64 sp) (U64 (W64 (1498554 + bias))) /\
                   (?stop q.
                      x64_malloc_two bias (MK_x64_state (x64_machine u2) (W64 (2633376 + bias))) (MK_x64_state stop q) /\
                      x64_malloc_frame bias sp (x64_machine u2) stop q /\
                      x64_terminates x64_read_step
                        (\u3. x64_pc u3 = W64 (2633392 + bias) /\
                              x64_first_read bias sp mode path desc (x64_wanted (x64_low_reg reply RAX) size) (x64_regs stop RAX) (x64_machine u3) /\
                              x64_dmem (x64_machine u3) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                              x64_stream_run (SUC (LENGTH input)) (x64_read_sample bias input) (x64_resize_sample bias)
                                bias sp mode desc input (x64_wanted (x64_low_reg reply RAX) size) (x64_regs stop RAX) [] (x64_machine u3)
                                (\result out.
                                   ?closed pc.
                                     x64_joint_close bias sp (MK_x64_state out (W64 (2633360 + bias))) (MK_x64_state closed pc) /\
                                     x64_close_frame bias sp out closed pc /\
                                     x64_prefix_frame result input (x64_dmem out) (x64_dmem closed) /\
                                     x64_bytes_at (x64_dmem closed) result input /\
                                     (?x. x64_load 8 (x64_dmem closed) (W64 (sp + 16)) = SOME x)))
                        (MK_x64_state stop q))` THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  X_GEN_TAC `u2:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `stop:x64_data` (X_CHOOSE_THEN `q:word64`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`stop:x64_data`; `q:word64`] THEN
  MP_TAC (REWRITE_RULE[x64_malloc_two; x64_pc; x64_machine; injectivity "x64_state"]
    (ASSUME `x64_malloc_two bias (MK_x64_state (x64_machine u2) (W64 (2633376 + bias))) (MK_x64_state stop q)`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN `x64_regs stop RAX = x64_arena bias /\ x64_dmem stop = x64_dmem (x64_machine u2)`
    (CONJUNCTS_THEN ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[X64_REGS_SET_REG; X64_DMEM_SET_REG]; ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
  EXISTS_TAC `\u3. x64_pc u3 = W64 (2633392 + bias) /\
                   x64_first_read bias sp mode path desc (x64_wanted (x64_low_reg reply RAX) size) (x64_regs stop RAX) (x64_machine u3) /\
                   x64_dmem (x64_machine u3) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                   x64_stream_run (SUC (LENGTH input)) (x64_read_sample bias input) (x64_resize_sample bias)
                     bias sp mode desc input (x64_wanted (x64_low_reg reply RAX) size) (x64_regs stop RAX) [] (x64_machine u3)
                     (\result out.
                        ?closed pc.
                          x64_joint_close bias sp (MK_x64_state out (W64 (2633360 + bias))) (MK_x64_state closed pc) /\
                          x64_close_frame bias sp out closed pc /\
                          x64_prefix_frame result input (x64_dmem out) (x64_dmem closed) /\
                          x64_bytes_at (x64_dmem closed) result input /\
                          (?x. x64_load 8 (x64_dmem closed) (W64 (sp + 16)) = SOME x))` THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  X_GEN_TAC `u3:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x < sp \/ x64_upper sp x ==> x64_dmem (x64_machine u3) (W64 x) = x64_dmem d (W64 x)` ASSUME_TAC THENL
   [X_GEN_TAC `x:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[x64_stat_reply; x64_answer; x64_seed; X64_DMEM_SET_REG; X64_DMEM_SET_MEM] THEN
    SUBGOAL_THEN `x64_store 8 (x64_store 8 (x64_store 8 (x64_store 8 (x64_dmem d) (W64 sp) (U64 (W64 (1498516 + bias)))) (W64 (sp + 240)) (U64 (W64 1))) (W64 sp) (U64 (W64 (1498554 + bias)))) (W64 sp) (U64 (W64 (1498609 + bias))) (W64 x) =
                  x64_store 8 (x64_store 8 (x64_store 8 (x64_dmem d) (W64 sp) (U64 (W64 (1498516 + bias)))) (W64 (sp + 240)) (U64 (W64 1))) (W64 sp) (U64 (W64 (1498554 + bias))) (W64 x)` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_LOCAL_OR_UPPER_STORE THEN EXISTS_TAC `sp:num` THEN
      ASM_REWRITE_TAC[LE_REFL; LE_ADD]; ALL_TAC] THEN
    SUBGOAL_THEN `x64_store 8 (x64_store 8 (x64_store 8 (x64_dmem d) (W64 sp) (U64 (W64 (1498516 + bias)))) (W64 (sp + 240)) (U64 (W64 1))) (W64 sp) (U64 (W64 (1498554 + bias))) (W64 x) =
                  x64_store 8 (x64_store 8 (x64_dmem d) (W64 sp) (U64 (W64 (1498516 + bias)))) (W64 (sp + 240)) (U64 (W64 1)) (W64 x)` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_LOCAL_OR_UPPER_STORE THEN EXISTS_TAC `sp:num` THEN
      ASM_REWRITE_TAC[LE_REFL; LE_ADD]; ALL_TAC] THEN
    SUBGOAL_THEN `x64_store 8 (x64_store 8 (x64_dmem d) (W64 sp) (U64 (W64 (1498516 + bias)))) (W64 (sp + 240)) (U64 (W64 1)) (W64 x) =
                  x64_store 8 (x64_dmem d) (W64 sp) (U64 (W64 (1498516 + bias))) (W64 x)` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_LOCAL_OR_UPPER_STORE THEN EXISTS_TAC `sp:num` THEN
      ASM_REWRITE_TAC[LE_REFL; LE_ADD]; ALL_TAC] THEN
    MATCH_MP_TAC X64_LOCAL_OR_UPPER_STORE THEN EXISTS_TAC `sp:num` THEN
    ASM_REWRITE_TAC[LE_REFL; LE_ADD];
    ALL_TAC] THEN
  MP_TAC (SPECL [`SUC (LENGTH (input:byte8 list))`; `bias:num`; `sp:num`; `mode:word64`; `desc:word64`;
                 `input:byte8 list`; `x64_wanted (x64_low_reg reply RAX) size`; `x64_regs stop RAX`;
                 `[]:byte8 list`; `x64_machine u3`;
                 `\result out.
                    ?closed pc.
                      x64_joint_close bias sp (MK_x64_state out (W64 (2633360 + bias))) (MK_x64_state closed pc) /\
                      x64_close_frame bias sp out closed pc /\
                      x64_prefix_frame result input (x64_dmem out) (x64_dmem closed) /\
                      x64_bytes_at (x64_dmem closed) result input /\
                      (?x. x64_load 8 (x64_dmem closed) (W64 (sp + 16)) = SOME x)`]
            X64_STREAM_FRAME_AND_UPPER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  (* Weaken stream postcondition to transport through x64_joint_close *)
  SUBGOAL_THEN `!n cap ptr xs sent P Q.
      (!r o'. P r o' ==> Q r o') /\
      x64_stream_run n (x64_read_sample bias input) (x64_resize_sample bias) bias sp mode desc input cap ptr xs sent P ==>
      x64_stream_run n (x64_read_sample bias input) (x64_resize_sample bias) bias sp mode desc input cap ptr xs sent Q`
    (fun hmono ->
      DISCH_THEN (fun hrun ->
        MATCH_MP_TAC hmono THEN
        EXISTS_TAC `\result out.
          (?closed pc.
             x64_joint_close bias sp (MK_x64_state out (W64 (2633360 + bias))) (MK_x64_state closed pc) /\
             x64_close_frame bias sp out closed pc /\
             x64_prefix_frame result input (x64_dmem out) (x64_dmem closed) /\
             x64_bytes_at (x64_dmem closed) result input /\
             (?x. x64_load 8 (x64_dmem closed) (W64 (sp + 16)) = SOME x)) /\
          result = x64_arena bias /\
          (!x. x64_outside_input bias sp input x \/ x64_upper sp x ==>
               x64_dmem out (W64 x) = x64_dmem (x64_machine u3) (W64 x))` THEN
        CONJ_TAC THENL [ALL_TAC; ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) hrun)])) THENL
   [INDUCT_TAC THEN REPEAT GEN_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THENL
     [UNDISCH_TAC `x64_stream_run 0 (x64_read_sample bias input) (x64_resize_sample bias) bias sp mode desc input cap ptr xs sent P` THEN
      REWRITE_TAC[x64_stream_run] THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `st0:x64_data` (X_CHOOSE_THEN `p0:word64` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      MAP_EVERY EXISTS_TAC [`st0:x64_data`; `p0:word64`] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
      EXISTS_TAC `\u. x64_pc u = W64 (2633360 + bias) /\
                      x64_close_at_call F bias sp mode desc (x64_used input) ptr (x64_machine u) /\
                      x64_dmem (x64_machine u) = x64_store 8 (x64_dmem st0) (W64 sp) (U64 (W64 (1498697 + bias))) /\
                      x64_bytes_at (x64_dmem (x64_machine u)) ptr input /\
                      x64_located bias sp ptr input /\
                      P ptr (x64_machine u)` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      UNDISCH_TAC `x64_stream_run (SUC n) (x64_read_sample bias input) (x64_resize_sample bias) bias sp mode desc input cap ptr xs sent P` THEN
      ONCE_REWRITE_TAC[x64_stream_run] THEN
      DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
       [DISJ1_TAC THEN
        UNDISCH_TAC `x64_stream_run 0 (x64_read_sample bias input) (x64_resize_sample bias) bias sp mode desc input cap ptr xs sent P` THEN
        REWRITE_TAC[x64_stream_run] THEN
        DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `st0:x64_data` (X_CHOOSE_THEN `p0:word64` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        MAP_EVERY EXISTS_TAC [`st0:x64_data`; `p0:word64`] THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
        EXISTS_TAC `\u. x64_pc u = W64 (2633360 + bias) /\
                        x64_close_at_call F bias sp mode desc (x64_used input) ptr (x64_machine u) /\
                        x64_dmem (x64_machine u) = x64_store 8 (x64_dmem st0) (W64 sp) (U64 (W64 (1498697 + bias))) /\
                        x64_bytes_at (x64_dmem (x64_machine u)) ptr input /\
                        x64_located bias sp ptr input /\
                        P ptr (x64_machine u)` THEN
        CONJ_TAC THENL
         [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
          REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        DISJ2_TAC THEN
        FIRST_X_ASSUM (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `ys:byte8 list` (X_CHOOSE_THEN `st0:x64_data` (X_CHOOSE_THEN `p0:word64`
            (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC [`ys:byte8 list`; `st0:x64_data`; `p0:word64`] THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        FIRST_X_ASSUM (DISJ_CASES_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
         [DISJ1_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
          EXISTS_TAC `\u. x64_pc u = W64 (2633392 + bias) /\
                          x64_dmem (x64_machine u) = x64_store 8 (x64_dmem st0) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                          x64_stream_run n (x64_read_sample bias input) (x64_resize_sample bias) bias sp mode desc input cap ptr (APPEND xs ys) (x64_machine u) P` THEN
          CONJ_TAC THENL
           [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
            REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
            FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `P:word64->x64_data->bool` THEN
            CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC];
          DISJ2_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
          EXISTS_TAC `\u. x64_pc u = W64 (2633424 + bias) /\
                          x64_reallocation bias sp mode desc cap ptr (APPEND xs ys) (x64_machine u) /\
                          x64_dmem (x64_machine u) = x64_store 8 (x64_dmem st0) (W64 sp) (U64 (W64 (1498655 + bias))) /\
                          (?rep0 q0.
                             x64_resize_sample bias (MK_x64_state (x64_machine u) (W64 (2633424 + bias))) (MK_x64_state rep0 q0) /\
                             x64_grow_frame bias sp (x64_machine u) rep0 q0 /\
                             x64_grow_success sp cap (x64_machine u) rep0 /\
                             x64_terminates x64_read_step
                               (\v. x64_pc v = W64 (2633392 + bias) /\
                                    x64_dmem (x64_machine v) = x64_store 8 (x64_dmem rep0) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                                    x64_stream_run n (x64_read_sample bias input) (x64_resize_sample bias) bias sp mode desc input (w64_add cap cap) (x64_regs rep0 RAX) (APPEND xs ys) (x64_machine v) P)
                               (MK_x64_state rep0 q0))` THEN
          CONJ_TAC THENL
           [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN
            DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
              (X_CHOOSE_THEN `rep0:x64_data` (X_CHOOSE_THEN `q0:word64`
                (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))))) THEN
            REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
            MAP_EVERY EXISTS_TAC [`rep0:x64_data`; `q0:word64`] THEN
            REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
            MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
            EXISTS_TAC `\v. x64_pc v = W64 (2633392 + bias) /\
                            x64_dmem (x64_machine v) = x64_store 8 (x64_dmem rep0) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                            x64_stream_run n (x64_read_sample bias input) (x64_resize_sample bias) bias sp mode desc input (w64_add cap cap) (x64_regs rep0 RAX) (APPEND xs ys) (x64_machine v) P` THEN
            CONJ_TAC THENL
             [X_GEN_TAC `v:x64_state` THEN BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
              REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
              FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `P:word64->x64_data->bool` THEN
              CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
              FIRST_ASSUM ACCEPT_TAC];
            FIRST_ASSUM ACCEPT_TAC]]]];
    X_GEN_TAC `result:word64` THEN X_GEN_TAC `out:x64_data` THEN BETA_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `closed:x64_data` (X_CHOOSE_THEN `pc:word64` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`closed:x64_data`; `pc:word64`] THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `x:num` THEN DISCH_TAC THEN
    MP_TAC (REWRITE_RULE[x64_joint_close; x64_pc; x64_machine; injectivity "x64_state"]
      (ASSUME `x64_joint_close bias sp (MK_x64_state out (W64 (2633360 + bias))) (MK_x64_state closed pc)`)) THEN
    DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC)) THEN
    REWRITE_TAC[x64_answer; X64_DMEM_SET_REG; X64_DMEM_SET_MEM] THEN
    SUBGOAL_THEN `x < sp \/ x64_upper sp x` ASSUME_TAC THENL
     [DISJ_CASES_TAC (ASSUME `x64_outside_input bias sp input x \/ x64_upper sp x`) THENL
       [DISJ1_TAC THEN MP_TAC (REWRITE_RULE[x64_outside_input] (ASSUME `x64_outside_input bias sp input x`)) THEN
        DISCH_THEN (ACCEPT_TAC o CONJUNCT1);
        DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_ensure (x64_dmem out) (sp + 16) (W64 x) = x64_dmem out (W64 x)` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_LOCAL_OR_UPPER_ENSURE THEN EXISTS_TAC `sp:num` THEN
      ASM_REWRITE_TAC[LE_ADD; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_dmem out (W64 x) = x64_dmem (x64_machine u3) (W64 x)` SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: `X64MainEntryMemory.v`, `X64MainBufferedABI.v`,                   *)
(* `X64MainBufferedImage.v`, and `X64MainSavedEntry.v`                       *)
(* ------------------------------------------------------------------------- *)
let x64_reserve = new_definition
 `x64_reserve (bias:num) (sp:num) (input:byte8 list) <=>
    x64_stack_room bias sp /\
    2642696 + bias + 2 * LENGTH input <= sp /\
    x64_placed bias input + x64_region_size + 24 <= sp`;;

let x64_background = new_definition
 `x64_background (bias:num) (sp:num) (input:byte8 list) (old:word64->byte8 option) : word64->byte8 option =
    agua_blank (x64_placed bias input) x64_region_size sp old`;;

let x64_origin = new_definition
 `x64_origin (f:elf_file) (bias:num) (value:num->word64) (sp:num) (input:byte8 list)
             (old:word64->byte8 option) : word64->byte8 option =
    elf_install_image f bias elf_checker_relocations value (x64_background bias sp input old)`;;

let x64_prepared_memory = new_definition
 `x64_prepared_memory (f:elf_file) (bias:num) (value:num->word64) (sp:num) (mode:word64)
                      (input:byte8 list) (old:word64->byte8 option) : word64->byte8 option =
    x64_seed (x64_seed (x64_origin f bias value sp input old) sp (W64 0)) (sp + 40) mode`;;

let x64_prepared_data = new_definition
 `x64_prepared_data (f:elf_file) (bias:num) (value:num->word64) (sp:num) (mode:word64)
                    (path:word64) (desc:word64) (input:byte8 list) (d:x64_data) : x64_data =
    x64_set_mem
      (x64_set_reg (x64_set_reg (x64_set_reg d RSP (W64 (sp + 8))) R12 path) RBP desc)
      (x64_prepared_memory f bias value sp mode input (x64_dmem d))`;;

let x64_tracks = new_definition
 `x64_tracks (f:elf_file) (bias:num) (value:num->word64) (sp:num) (input:byte8 list)
             (old:word64->byte8 option) (entry:x64_data) <=>
    !x. x64_outside_input bias sp input x ==>
        x64_dmem entry (W64 x) = x64_origin f bias value sp input old (W64 x)`;;

let x64_buffered_file = new_definition
 `x64_buffered_file (f:elf_file) (text:byte8 list) (pins:byte8 list) <=>
    elf_extent f = 2711704 /\
    elf_file_at f 1496380 text /\ LENGTH text = 1132694 /\
    elf_file_at f 12400 pins /\ LENGTH pins = 1441908 /\
    elf_file_at f 1494402 x64_fallback_text /\
    elf_file_at f 1494420 x64_size_text /\
    elf_file_at f 1494458 x64_start_text /\
    elf_file_at f 1494496 x64_read_text /\
    x64_end_file f /\
    elf_file_at f 1494583 x64_back_text /\
    elf_file_at f 1494539 x64_grow_text /\
    x64_setup_file f /\
    elf_file_at f 1494642 x64_result_text /\
    x64_entry_file f /\
    elf_file_at f 1494720 x64_update_text /\
    elf_file_at f 1494731 x64_hint_text /\
    elf_file_at f 1494775 x64_select_text /\
    elf_file_at f 1494933 x64_serial_text /\
    elf_file_at f 1494948 x64_main_call /\
    elf_file_at f 1494802 x64_phase_a_text /\
    elf_file_at f 1495782 x64_out_return_accept`;;

let x64_buffered_abi = new_definition
 `x64_buffered_abi (bias:num) (sp:num) (input:byte8 list) (pins:byte8 list)
                   (text:byte8 list) (entry:x64_data) <=>
    x64_bytes_at (x64_dmem entry) (W64 (1500476 + bias)) text /\
    x64_text_apart (1500476 + bias) (LENGTH text)
      (x64_placed bias input) x64_region_size
      (2642696 + bias) (LENGTH input)
      (12400 + bias) (LENGTH pins) sp /\
    abi_call (x64_placed bias input) x64_region_size
      (2642696 + bias) (12400 + bias) sp input pins (x64_return_pc bias) entry`;;

let X64_PREPARED_BELOW_UPPER = prove
 (`!f bias value sp mode input old x.
     x64_stack_top sp /\ (x < sp \/ x64_upper sp x) ==>
     x64_prepared_memory f bias value sp mode input old (W64 x) =
     x64_origin f bias value sp input old (W64 x)`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[x64_prepared_memory; x64_seed] THEN
  SUBGOAL_THEN `x64_store 8 (x64_store 8 (x64_origin f bias value sp input old) (W64 sp) (U64 (W64 0))) (W64 (sp + 40)) (U64 mode) (W64 x) =
                x64_store 8 (x64_origin f bias value sp input old) (W64 sp) (U64 (W64 0)) (W64 x)` SUBST1_TAC THENL
   [MATCH_MP_TAC X64_LOCAL_OR_UPPER_STORE THEN EXISTS_TAC `sp:num` THEN
    ASM_REWRITE_TAC[LE_ADD; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_LOCAL_OR_UPPER_STORE THEN EXISTS_TAC `sp:num` THEN
    ASM_REWRITE_TAC[LE_REFL; LE_ADD]]);;

let X64_PREPARED_UPPER = prove
 (`!f bias value sp mode input old x.
     x64_reserve bias sp input /\ x64_stack_top sp /\ x64_upper sp x ==>
     x64_prepared_memory f bias value sp mode input old (W64 x) = old (W64 x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_reserve; x64_stack_room; x64_stack_top; x64_upper] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  SUBGOAL_THEN `x64_prepared_memory f bias value sp mode input old (W64 x) =
                x64_origin f bias value sp input old (W64 x)` SUBST1_TAC THENL
   [MATCH_MP_TAC X64_PREPARED_BELOW_UPPER THEN
    REWRITE_TAC[x64_stack_top; x64_upper] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[x64_origin] THEN
  SUBGOAL_THEN `x < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `U64 (W64 x) = x` ASSUME_TAC THENL
   [REWRITE_TAC[U64_W64] THEN MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `elf_install_image f bias elf_checker_relocations value (x64_background bias sp input old) (W64 x) =
                x64_background bias sp input old (W64 x)` SUBST1_TAC THENL
   [MATCH_MP_TAC X64_PINNED_ELF_OUTSIDE_UNCHANGED THEN DISJ2_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp + 336` THEN ASM_REWRITE_TAC[LE_ADD]];
    ALL_TAC] THEN
  REWRITE_TAC[x64_background; agua_blank; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~((x64_placed bias input <= x /\ x < x64_placed bias input + x64_region_size) \/
                  (sp - 24 <= x /\ x < sp + 8))` (fun h -> REWRITE_TAC[h]) THEN
  REWRITE_TAC[DE_MORGAN_THM; NOT_LT] THEN CONJ_TAC THENL
   [DISJ2_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x64_placed bias input + x64_region_size + 24` THEN
      ASM_REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL; LE_ADD];
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp + 336` THEN ASM_REWRITE_TAC[LE_ADD]];
    DISJ2_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp + 336` THEN
    ASM_REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_PREPARED_FALLBACK = prove
 (`!f bias value sp mode path desc input d.
     x64_stack_room bias sp ==>
     x64_fallback_state sp mode path desc
       (x64_prepared_memory f bias value sp mode input (x64_dmem d))
       (x64_prepared_data f bias value sp mode path desc input d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_stack_room] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[x64_fallback_state; x64_prepared_data; x64_prepared_memory;
              X64_REGS_SET_MEM; X64_REGS_SET_REG; X64_DMEM_SET_MEM; distinctness "reg16"] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[X64_SEED_READ];
    EXISTS_TAC `U64 (W64 0)` THEN
    REWRITE_TAC[x64_call_sp; X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"; X64_W64_SUB_8] THEN
    SUBGOAL_THEN `x64_load 8 (x64_seed (x64_seed (x64_origin f bias value sp input (x64_dmem d)) sp (W64 0)) (sp + 40) mode) (W64 sp) =
                  x64_load 8 (x64_seed (x64_origin f bias value sp input (x64_dmem d)) sp (W64 0)) (W64 sp)` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_SEED_LOCAL_DISJOINT THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 248` THEN
        ASM_REWRITE_TAC[GSYM ADD_ASSOC; LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
        MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 248` THEN
        ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
        DISJ2_TAC THEN REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
      REWRITE_TAC[X64_SEED_READ]]]);;

let X64_TRACKED_SLICE = prove
 (`!f bias value sp input old entry a xs.
     x64_stack_room bias sp /\ x64_tracks f bias value sp input old entry /\
     a + LENGTH xs <= 2642696 /\
     x64_bytes_at (x64_origin f bias value sp input old) (W64 (a + bias)) xs ==>
     x64_bytes_at (x64_dmem entry) (W64 (a + bias)) xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_stack_room; x64_tracks; X64_BYTES_AT_INDEX] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[X64_W64_OFFSET_W64] THEN
  SUBGOAL_THEN `x64_outside_input bias sp input ((a + bias) + i)` ASSUME_TAC THENL
   [REWRITE_TAC[x64_outside_input] THEN
    SUBGOAL_THEN `(a + bias) + i < 2642696 + bias` ASSUME_TAC THENL
     [SUBGOAL_THEN `(a + bias) + i = (a + i) + bias` SUBST1_TAC THENL
       [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
        REWRITE_TAC[LT_ADD_RCANCEL] THEN MATCH_MP_TAC LTE_TRANS THEN
        EXISTS_TAC `a + LENGTH (xs:byte8 list)` THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `!x. x64_outside_input bias sp input x ==>
                    x64_dmem entry (W64 x) = x64_origin f bias value sp input old (W64 x)` THEN
  DISCH_THEN (fun ht -> MP_TAC (SPEC `(a + bias) + i` ht)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  ONCE_REWRITE_TAC[GSYM X64_W64_OFFSET_W64] THEN FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_TRACKED_ZERO = prove
 (`!f bias value sp input old entry x.
     x64_reserve bias sp input /\ x64_tracks f bias value sp input old entry /\
     ((x64_placed bias input <= x /\ x < x64_placed bias input + x64_region_size) \/
      (sp - 24 <= x /\ x < sp)) ==>
     x64_dmem entry (W64 x) = SOME (B8 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_reserve; x64_stack_room; x64_tracks] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC (SPECL [`bias:num`; `input:byte8 list`] X64_PLACED_BOUNDS) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `2642696 + bias + LENGTH (input:byte8 list) <= x64_placed bias input` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696 + bias + x64_region_size + LENGTH (input:byte8 list)` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `2642696 + bias + x64_region_size + LENGTH (input:byte8 list) =
                    (2642696 + bias + LENGTH input) + x64_region_size` SUBST1_TAC THENL
       [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w)); REWRITE_TAC[LE_ADD]];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `2642696 + bias + LENGTH (input:byte8 list) <= sp - 24` ASSUME_TAC THENL
   [SUBGOAL_THEN `(2642696 + bias + LENGTH (input:byte8 list)) + 24 <= (sp - 24) + 24` MP_TAC THENL
     [SUBGOAL_THEN `(sp - 24) + 24 = sp` SUBST1_TAC THENL
       [MATCH_MP_TAC SUB_ADD THEN MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC `x64_placed bias input + x64_region_size + 24` THEN
        CONJ_TAC THENL [REWRITE_TAC[ADD_ASSOC; LE_ADDR]; FIRST_ASSUM ACCEPT_TAC];
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x64_placed bias input + x64_region_size + 24` THEN
        CONJ_TAC THENL
         [GEN_REWRITE_TAC RAND_CONV [ADD_ASSOC] THEN REWRITE_TAC[LE_ADD_RCANCEL] THEN MATCH_MP_TAC LE_TRANS THEN
          EXISTS_TAC `x64_placed bias input` THEN ASM_REWRITE_TAC[LE_ADD];
          FIRST_ASSUM ACCEPT_TAC]];
      REWRITE_TAC[LE_ADD_RCANCEL] THEN DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `x < sp /\ 2642696 + bias + LENGTH (input:byte8 list) <= x` (CONJUNCTS_THEN ASSUME_TAC) THENL
   [DISJ_CASES_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
      (ASSUME `x64_placed bias input <= x /\ x < x64_placed bias input + x64_region_size \/ sp - 24 <= x /\ x < sp`) THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `x64_placed bias input + x64_region_size` THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x64_placed bias input + x64_region_size + 24` THEN
          ASM_REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL; LE_ADD]];
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x64_placed bias input` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp - 24` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 248` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[LE_ADD];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_dmem entry (W64 x) = x64_origin f bias value sp input old (W64 x)` SUBST1_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[x64_outside_input] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[x64_origin] THEN
  SUBGOAL_THEN `elf_install_image f bias elf_checker_relocations value (x64_background bias sp input old) (W64 x) =
                x64_background bias sp input old (W64 x)` SUBST1_TAC THENL
   [MATCH_MP_TAC X64_PINNED_ELF_OUTSIDE_UNCHANGED THEN DISJ2_TAC THEN
    REWRITE_TAC[U64_W64] THEN ASM_SIMP_TAC[MOD_LT] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696 + bias + LENGTH (input:byte8 list)` THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL; LE_ADD];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[x64_background] THEN MATCH_MP_TAC AGUA_BLANK_BYTE THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISJ_CASES_TAC (ASSUME `x64_placed bias input <= x /\ x < x64_placed bias input + x64_region_size \/ sp - 24 <= x /\ x < sp`) THENL
   [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISJ2_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[LE_ADD]]]);;

let X64_MOVE_WORDS = prove
 (`!sp rs target m n.
     x64_caller_words sp rs target m /\
     (!x. x64_upper sp x ==> n (W64 x) = m (W64 x)) ==>
     x64_caller_words sp rs target n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_caller_words; x64_incoming_return; X64_BYTES_AT_INDEX; X64_LEN_SAVED_WORDS] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) ASSUME_TAC) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[X64_W64_OFFSET_W64] THEN
    SUBGOAL_THEN `(n:word64->byte8 option) (W64 ((sp + 336) + i)) = (m:word64->byte8 option) (W64 ((sp + 336) + i))` SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[x64_upper; LE_ADD] THEN
      REWRITE_TAC[GSYM ADD_ASSOC; LT_ADD_LCANCEL] THEN
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `336 + 48` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[LT_ADD_LCANCEL]; CONV_TAC NUM_REDUCE_CONV];
      ONCE_REWRITE_TAC[GSYM X64_W64_OFFSET_W64] THEN FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    SUBGOAL_THEN `x64_load 8 n (W64 (sp + 384)) = x64_load 8 m (W64 (sp + 384))` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_LOAD_EXT THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REWRITE_TAC[X64_W64_OFFSET_W64] THEN FIRST_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[x64_upper; GSYM ADD_ASSOC] THEN CONJ_TAC THENL
       [REWRITE_TAC[LE_ADD_LCANCEL] THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `384` THEN
        REWRITE_TAC[LE_ADD] THEN CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[LT_ADD_LCANCEL] THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `384 + 8` THEN
        ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
      FIRST_ASSUM ACCEPT_TAC]]);;

let X64_MAIN_BUFFERED_ABI = prove
 (`!f text pins bias value sp mode input old entry.
     x64_buffered_file f text pins /\
     x64_reserve bias sp input /\
     x64_tracks f bias value sp input old entry /\
     x64_call_args bias sp mode (x64_used input) (x64_arena bias)
       (W64 (x64_placed bias input)) (x64_return_pc bias) entry /\
     x64_bytes_at (x64_dmem entry) (x64_arena bias) input ==>
     x64_buffered_abi bias sp input pins text entry`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MP_TAC (REWRITE_RULE[x64_buffered_file] (ASSUME `x64_buffered_file f text pins`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[x64_reserve] (ASSUME `x64_reserve bias sp input`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC (REWRITE_RULE[x64_stack_room] (ASSUME `x64_stack_room bias sp`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[x64_call_args]
    (ASSUME `x64_call_args bias sp mode (x64_used input) (x64_arena bias) (W64 (x64_placed bias input)) (x64_return_pc bias) entry`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (SPECL [`bias:num`; `input:byte8 list`] X64_PLACED_BOUNDS) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `2642696 + bias < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 248` THEN ASM_REWRITE_TAC[LE_ADD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `2642696 + bias + LENGTH (input:byte8 list) <= x64_placed bias input` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696 + bias + x64_region_size + LENGTH (input:byte8 list)` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `2642696 + bias + x64_region_size + LENGTH (input:byte8 list) =
                    (2642696 + bias + LENGTH input) + x64_region_size` SUBST1_TAC THENL
       [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w)); REWRITE_TAC[LE_ADD]];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_placed bias input + x64_region_size <= sp - 24` ASSUME_TAC THENL
   [SUBGOAL_THEN `(x64_placed bias input + x64_region_size) + 24 <= (sp - 24) + 24` MP_TAC THENL
     [SUBGOAL_THEN `(sp - 24) + 24 = sp` SUBST1_TAC THENL
       [MATCH_MP_TAC SUB_ADD THEN MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC `x64_placed bias input + x64_region_size + 24` THEN
        CONJ_TAC THENL [REWRITE_TAC[ADD_ASSOC; LE_ADDR]; FIRST_ASSUM ACCEPT_TAC];
        ASM_REWRITE_TAC[GSYM ADD_ASSOC]];
      REWRITE_TAC[LE_ADD_RCANCEL] THEN DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `sp + 8 < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 248` THEN
    ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_bytes_at (x64_dmem entry) (W64 (12400 + bias)) pins` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_TRACKED_SLICE THEN
    MAP_EVERY EXISTS_TAC [`f:elf_file`; `value:num->word64`; `sp:num`; `input:byte8 list`; `old:word64->byte8 option`] THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[x64_origin] THEN MATCH_MP_TAC X64_ELF_EMBEDDED_PINS THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[x64_buffered_abi] THEN REPEAT CONJ_TAC THENL
   [(* 1. Checker .text loaded at 1500476 + bias *)
    MATCH_MP_TAC X64_TRACKED_SLICE THEN
    MAP_EVERY EXISTS_TAC [`f:elf_file`; `value:num->word64`; `sp:num`; `input:byte8 list`; `old:word64->byte8 option`] THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[x64_origin] THEN MATCH_MP_TAC X64_ELF_EMBEDDED_CHECKER_TEXT THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    (* 2. TextApart *)
    REWRITE_TAC[x64_text_apart; x64_abi_address] THEN X_GEN_TAC `x:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `x < WORD64_MOD` ASSUME_TAC THENL
     [FIRST_X_ASSUM (DISJ_CASES_THEN2
       (DISJ_CASES_THEN2 (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))
       (DISJ_CASES_THEN2 (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))) THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 8` THEN CONJ_TAC THENL
         [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
           [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `x64_placed bias input + x64_region_size` THEN
            ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp - 24` THEN
            ASM_REWRITE_TAC[SUB_LE];
            REWRITE_TAC[LE_ADD]];
          FIRST_ASSUM ACCEPT_TAC];
        MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 8` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 8` THEN CONJ_TAC THENL
         [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
           [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias + LENGTH (input:byte8 list)` THEN
            CONJ_TAC THENL
             [UNDISCH_TAC `x < (2642696 + bias) + LENGTH (input:byte8 list)` THEN
              REWRITE_TAC[GSYM ADD_ASSOC] THEN DISCH_THEN ACCEPT_TAC;
              MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x64_placed bias input` THEN
              ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_TRANS THEN
              EXISTS_TAC `x64_placed bias input + x64_region_size + 24` THEN ASM_REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL; LE_ADD]];
            REWRITE_TAC[LE_ADD]];
          FIRST_ASSUM ACCEPT_TAC];
        MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
         [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `(12400 + bias) + LENGTH (pins:byte8 list)` THEN
          CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `(12400 + bias) + 1441908 = (12400 + 1441908) + bias` SUBST1_TAC THENL
             [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
              REWRITE_TAC[LE_ADD_RCANCEL] THEN CONV_TAC NUM_REDUCE_CONV]];
          FIRST_ASSUM ACCEPT_TAC]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[U64_W64; MOD_LT] THEN
    FIRST_X_ASSUM (DISJ_CASES_THEN2
      (DISJ_CASES_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
      (DISJ_CASES_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THENL
     [DISJ2_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(1500476 + bias) + 1132694 = (1500476 + 1132694) + bias` SUBST1_TAC THENL
         [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
          REWRITE_TAC[LE_ADD_RCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x64_placed bias input` THEN CONJ_TAC THENL
         [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696 + bias + LENGTH (input:byte8 list)` THEN
          ASM_REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL; LE_ADD];
          FIRST_ASSUM ACCEPT_TAC]];
      DISJ2_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(1500476 + bias) + 1132694 = (1500476 + 1132694) + bias` SUBST1_TAC THENL
         [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
          REWRITE_TAC[LE_ADD_RCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp - 24` THEN CONJ_TAC THENL
         [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x64_placed bias input + x64_region_size` THEN
          ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_TRANS THEN
          EXISTS_TAC `x64_placed bias input` THEN CONJ_TAC THENL
           [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696 + bias + LENGTH (input:byte8 list)` THEN
            ASM_REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL; LE_ADD];
            REWRITE_TAC[LE_ADD]];
          FIRST_ASSUM ACCEPT_TAC]];
      DISJ2_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(1500476 + bias) + 1132694 = (1500476 + 1132694) + bias` SUBST1_TAC THENL
         [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
          REWRITE_TAC[LE_ADD_RCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
        FIRST_ASSUM ACCEPT_TAC];
      DISJ1_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `(12400 + bias) + LENGTH (pins:byte8 list)` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(12400 + bias) + 1441908 = (12400 + 1441908) + bias` SUBST1_TAC THENL
         [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
          REWRITE_TAC[LE_ADD_RCANCEL] THEN CONV_TAC NUM_REDUCE_CONV]]];
    (* 3. Exact abi_call *)
    REWRITE_TAC[abi_call; abi_setup_registers; abi_bytes_loaded; abi_zero_region] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[x64_arena];
      ASM_REWRITE_TAC[x64_used];
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      (* input bytes loaded *)
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC (REWRITE_RULE[X64_BYTES_AT_INDEX; x64_arena; X64_W64_OFFSET_W64]
        (ASSUME `x64_bytes_at (x64_dmem entry) (x64_arena bias) input`)) THEN
      DISCH_THEN (fun h -> MATCH_MP_TAC h THEN FIRST_ASSUM ACCEPT_TAC);
      (* pins bytes loaded *)
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC (REWRITE_RULE[X64_BYTES_AT_INDEX; X64_W64_OFFSET_W64]
        (ASSUME `x64_bytes_at (x64_dmem entry) (W64 (12400 + bias)) pins`)) THEN
      DISCH_THEN (fun h -> MATCH_MP_TAC h THEN FIRST_ASSUM ACCEPT_TAC);
      (* zero region *)
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC X64_TRACKED_ZERO THEN
      MAP_EVERY EXISTS_TAC [`f:elf_file`; `bias:num`; `value:num->word64`; `sp:num`; `input:byte8 list`; `old:word64->byte8 option`] THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      DISJ1_TAC THEN ASM_REWRITE_TAC[LE_ADD; LT_ADD_LCANCEL];
      (* base + size < WORD64_MOD *)
      MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp - 24` THEN ASM_REWRITE_TAC[SUB_LE];
        MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 8` THEN ASM_REWRITE_TAC[LE_ADD]];
      (* ip + LENGTH input < WORD64_MOD *)
      MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x64_placed bias input` THEN
        ASM_REWRITE_TAC[GSYM ADD_ASSOC] THEN MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC `x64_placed bias input + x64_region_size + 24` THEN ASM_REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL; LE_ADD];
        MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 8` THEN ASM_REWRITE_TAC[LE_ADD]];
      (* pp + LENGTH pins < WORD64_MOD *)
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(12400 + bias) + 1441908 = (12400 + 1441908) + bias` SUBST1_TAC THENL
         [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
          REWRITE_TAC[LT_ADD_RCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
        FIRST_ASSUM ACCEPT_TAC];
      (* input disjoint from region *)
      X_GEN_TAC `x:num` THEN DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC) THEN
      REWRITE_TAC[GSYM ADD_ASSOC] THEN DISCH_TAC THEN
      DISJ1_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias + LENGTH (input:byte8 list)` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      (* pins disjoint from region *)
      X_GEN_TAC `x:num` THEN DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC) THEN
      DISJ1_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `(12400 + bias) + LENGTH (pins:byte8 list)` THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `(12400 + bias) + 1441908 = (12400 + 1441908) + bias` SUBST1_TAC THENL
           [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
            REWRITE_TAC[LT_ADD_RCANCEL] THEN CONV_TAC NUM_REDUCE_CONV]];
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696 + bias + LENGTH (input:byte8 list)` THEN
        ASM_REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL; LE_ADD]];
      (* input disjoint from pins *)
      X_GEN_TAC `x:num` THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
      REWRITE_TAC[DE_MORGAN_THM; NOT_LT] THEN DISJ2_TAC THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(12400 + bias) + 1441908 = (12400 + 1441908) + bias` SUBST1_TAC THENL
         [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
          REWRITE_TAC[LE_ADD_RCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
        FIRST_ASSUM ACCEPT_TAC];
      (* return word at sp *)
      UNDISCH_TAC `x64_load 8 (x64_dmem entry) (x64_regs entry RSP) = SOME (U64 (x64_return_pc bias))` THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
      (* stack window [sp-24 .. sp+8) owned and disjoint from region/input/pins *)
      X_GEN_TAC `x:num` THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      REPEAT CONJ_TAC THENL
       [DISJ_CASES_TAC (SPECL [`x:num`; `sp:num`] LTE_CASES) THENL
         [REWRITE_TAC[abi_owned] THEN EXISTS_TAC `B8 0` THEN
          MATCH_MP_TAC X64_TRACKED_ZERO THEN
          MAP_EVERY EXISTS_TAC [`f:elf_file`; `bias:num`; `value:num->word64`; `sp:num`; `input:byte8 list`; `old:word64->byte8 option`] THEN
          REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
          DISJ2_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[abi_owned] THEN
          SUBGOAL_THEN `x = sp + (x - sp)` SUBST1_TAC THENL
           [CONV_TAC SYM_CONV THEN GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN
            MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC;
            ALL_TAC] THEN
          SUBGOAL_THEN `x - sp < 8` ASSUME_TAC THENL
           [SUBGOAL_THEN `sp + (x - sp) < sp + 8` MP_TAC THENL
             [SUBGOAL_THEN `sp + (x - sp) = x` SUBST1_TAC THENL
               [GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC;
                FIRST_ASSUM ACCEPT_TAC];
              REWRITE_TAC[LT_ADD_LCANCEL] THEN DISCH_THEN ACCEPT_TAC];
            ALL_TAC] THEN
          REWRITE_TAC[GSYM X64_W64_OFFSET_W64] THEN
          MP_TAC (SPECL [`8`; `x64_dmem entry`; `W64 sp`] X64_LOAD_OWNED) THEN
          SUBGOAL_THEN `?v. x64_load 8 (x64_dmem entry) (W64 sp) = SOME v` (fun h -> REWRITE_TAC[h]) THENL
           [EXISTS_TAC `U64 (x64_return_pc bias)` THEN
            UNDISCH_TAC `x64_load 8 (x64_dmem entry) (x64_regs entry RSP) = SOME (U64 (x64_return_pc bias))` THEN
            ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
            DISCH_THEN (fun h -> MP_TAC (SPEC `x - sp` h)) THEN
            ASM_REWRITE_TAC[x64_owned] THEN DISCH_THEN ACCEPT_TAC]];
        DISJ2_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp - 24` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[DE_MORGAN_THM; NOT_LT] THEN DISJ2_TAC THEN
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp - 24` THEN CONJ_TAC THENL
         [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x64_placed bias input` THEN
          ASM_REWRITE_TAC[GSYM ADD_ASSOC] THEN MATCH_MP_TAC LE_TRANS THEN
          EXISTS_TAC `x64_placed bias input + x64_region_size` THEN ASM_REWRITE_TAC[LE_ADD];
          FIRST_ASSUM ACCEPT_TAC];
        REWRITE_TAC[DE_MORGAN_THM; NOT_LT] THEN DISJ2_TAC THEN
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `(12400 + bias) + 1441908 = (12400 + 1441908) + bias` SUBST1_TAC THENL
           [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
            REWRITE_TAC[LE_ADD_RCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
          MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp - 24` THEN CONJ_TAC THENL
           [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x64_placed bias input` THEN CONJ_TAC THENL
             [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696 + bias + LENGTH (input:byte8 list)` THEN
              ASM_REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL; LE_ADD];
              MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x64_placed bias input + x64_region_size` THEN
              ASM_REWRITE_TAC[LE_ADD]];
            FIRST_ASSUM ACCEPT_TAC]]];
      (* 24 <= sp *)
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x64_placed bias input + x64_region_size + 24` THEN
      CONJ_TAC THENL [REWRITE_TAC[ADD_ASSOC; LE_ADDR]; FIRST_ASSUM ACCEPT_TAC];
      (* sp + 8 < WORD64_MOD *)
      FIRST_ASSUM ACCEPT_TAC]]);;

(* Helper: exact ELF embedding of both x64_read_all_loaded and x64_region_code_all *)
let X64_ORIGIN_LOADED_ALL = prove
 (`!f text pins bias value sp input old.
     x64_buffered_file f text pins /\ x64_stack_room bias sp ==>
     x64_read_all_loaded (x64_origin f bias value sp input old) bias /\
     x64_region_code_all (x64_origin f bias value sp input old) bias`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_buffered_file; x64_stack_room] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `2642696 + bias < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 248` THEN ASM_REWRITE_TAC[LE_ADD]];
    ALL_TAC] THEN
  REWRITE_TAC[x64_origin; x64_read_all_loaded; x64_region_code_all; x64_region_code_loaded; x64_loop_body_at] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC X64_ELF_EMBEDDED_FALLBACK_TEXT THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_ELF_EMBEDDED_SIZE_TEXT THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_ELF_EMBEDDED_START_TEXT THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_ELF_EMBEDDED_READ_TEXT THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_ELF_EMBEDDED_END_FILE THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_ELF_EMBEDDED_BACK_TEXT THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_ELF_EMBEDDED_GROW_TEXT THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_ELF_EMBEDDED_RETURN_ACCEPT THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC (SPECL [`f:elf_file`; `bias:num`; `value:num->word64`; `x64_background bias sp input old`] X64_ELF_EMBEDDED_SETUP_FILE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN (ACCEPT_TAC o CONJUNCT1);
    MATCH_MP_TAC X64_ELF_EMBEDDED_RO_SLICE THEN
    MP_TAC (REWRITE_RULE[x64_setup_file] (ASSUME `x64_setup_file f`)) THEN
    DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC) THEN
    ASM_REWRITE_TAC[X64_LEN_SAVED_WORD] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_RESULT_TEXT THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC (SPECL [`f:elf_file`; `bias:num`; `value:num->word64`; `x64_background bias sp input old`] X64_ELF_EMBEDDED_ENTRY_FILE) THEN
    ASM_REWRITE_TAC[x64_entry_loaded] THEN DISCH_THEN (ACCEPT_TAC o CONJUNCT1);
    MATCH_MP_TAC X64_ELF_EMBEDDED_RO_SLICE THEN
    MP_TAC (REWRITE_RULE[x64_entry_file] (ASSUME `x64_entry_file f`)) THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[X64_LEN_SAVED_WORD] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_RO_SLICE THEN
    MP_TAC (REWRITE_RULE[x64_entry_file] (ASSUME `x64_entry_file f`)) THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[X64_LEN_SAVED_WORD] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_RO_SLICE THEN
    MP_TAC (REWRITE_RULE[x64_entry_file] (ASSUME `x64_entry_file f`)) THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[X64_LEN_SAVED_WORD] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_UPDATE_TEXT THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_ELF_EMBEDDED_HINT_TEXT THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_ELF_EMBEDDED_RETURN_ACCEPT THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_ELF_EMBEDDED_CALLER_LOADED THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* Grand End-to-End Capstone (`X64MainSavedEntry.saved_abi_page` + `X64MainBufferedImage`):
   Starting directly at fallback PC `1498498 + bias` on `x64_prepared_data`, concrete x86-64
   execution through `fstat`, `malloc`, streamed `read` + `realloc`, `close`, region `mmap`,
   180 `madvise` visits, signed mode dispatch, and serial checker `CALL` delivers an actual
   checker entry state at `x64_start_pc bias` satisfying:
     1. Full `x64_buffered_abi` (`abi_call` + `x64_text_apart` + loaded 1,132,694-byte `.text`)
     2. Exact preserved `x64_caller_words` (all 6 callee-saved words + incoming return word)
     3. Exact 4 KiB-aligned page base `U64 (x64_regs entry R8) = x64_placed bias input`,
        `U64 (x64_regs entry R8) MOD 4096 = 0`, and `x64_regs entry R9 = W64 x64_region_size`
     4. Exact `x64_loaded_image` for `.text` and `x64_saves_writable`! *)
let X64_MAIN_SAVED_ABI_PAGE = prove
 (`!f text pins bias value sp mode path desc input d rs target.
     x64_buffered_file f text pins /\
     x64_reserve bias sp input /\
     x64_sequential_mode mode /\
     x64_stack_top sp /\
     x64_caller_words sp rs target (x64_dmem d) ==>
     let start_d = x64_prepared_data f bias value sp mode path desc input d in
     x64_terminates x64_read_step
       (\u1. x64_pc u1 = W64 (2633328 + bias) /\
             (?reply p size.
                x64_terminates x64_read_step
                  (\u2. x64_pc u2 = W64 (2633376 + bias) /\
                        (?stop q.
                           x64_terminates x64_read_step
                             (\u3. x64_pc u3 = W64 (2633392 + bias) /\
                                   x64_stream_run (SUC (LENGTH input))
                                     (x64_read_sample bias input) (x64_resize_sample bias)
                                     bias sp mode desc input
                                     (x64_wanted (x64_low_reg reply RAX) size) (x64_regs stop RAX) []
                                     (x64_machine u3)
                                     (\result out.
                                        ?closed pc.
                                          x64_region_path (x64_page_map bias sp (LENGTH input)) (x64_redirect bias)
                                            bias sp mode (x64_arena bias) input closed pc
                                            (\base final.
                                               base = x64_placed bias input /\
                                               (?entry.
                                                  x64_terminates x64_caller_step
                                                    (\u. u = MK_x64_state entry (x64_start_pc bias))
                                                    (MK_x64_state final (W64 (1498871 + bias))) /\
                                                  x64_buffered_abi bias sp input pins text entry /\
                                                  x64_caller_words sp rs target (x64_dmem entry) /\
                                                  U64 (x64_regs entry R8) = x64_placed bias input /\
                                                  U64 (x64_regs entry R8) MOD 4096 = 0 /\
                                                  x64_regs entry R9 = W64 x64_region_size /\
                                                  x64_loaded_image (x64_text_image (1500476 + bias) text) (x64_dmem entry) /\
                                                  x64_saves_writable (x64_dmem entry) sp))))
                             (MK_x64_state stop q)))
                  (MK_x64_state reply p)))
       (MK_x64_state start_d (W64 (1498498 + bias)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  ABBREV_TAC `start_d = x64_prepared_data f bias value sp mode path desc input d` THEN
  MP_TAC (REWRITE_RULE[x64_reserve] (ASSUME `x64_reserve bias sp input`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC (REWRITE_RULE[x64_stack_room] (ASSUME `x64_stack_room bias sp`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (SPECL [`bias:num`; `input:byte8 list`] X64_PLACED_BOUNDS) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `sp + 48 < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 248` THEN
    ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `x64_placed bias input + x64_region_size <= sp` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x64_placed bias input + x64_region_size + 24` THEN
    ASM_REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL; LE_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN `2642696 + bias + 2 <= sp` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x64_placed bias input + x64_region_size + 24` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696 + bias + x64_region_size + LENGTH (input:byte8 list)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL; x64_region_size] THEN
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `6253472382992` THEN
        REWRITE_TAC[LE_ADD] THEN CONV_TAC NUM_REDUCE_CONV;
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x64_placed bias input` THEN
        ASM_REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL; LE_ADD]];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (input:byte8 list) < WORD64_HALF` ASSUME_TAC THENL
   [SUBGOAL_THEN `2 * LENGTH (input:byte8 list) < WORD64_MOD` MP_TAC THENL
     [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696 + bias + 2 * LENGTH (input:byte8 list)` THEN
        CONJ_TAC THENL [REWRITE_TAC[ADD_ASSOC; LE_ADDR]; FIRST_ASSUM ACCEPT_TAC];
        MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 248` THEN ASM_REWRITE_TAC[LE_ADD]];
      SUBGOAL_THEN `WORD64_MOD = 2 * WORD64_HALF` SUBST1_TAC THENL
       [REWRITE_TAC[WORD64_MOD; WORD64_HALF] THEN CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[LT_MULT_LCANCEL] THEN DISCH_THEN (ACCEPT_TAC o CONJUNCT2)]];
    ALL_TAC] THEN
  MP_TAC (SPECL [`f:elf_file`; `text:byte8 list`; `pins:byte8 list`; `bias:num`; `value:num->word64`;
                 `sp:num`; `input:byte8 list`; `x64_dmem d`] X64_ORIGIN_LOADED_ALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `!base_va zs. x64_bytes_at (x64_origin f bias value sp input (x64_dmem d)) (W64 (base_va + bias)) zs /\
                             base_va + LENGTH zs <= 2642696 ==>
                             x64_bytes_at (x64_prepared_memory f bias value sp mode input (x64_dmem d)) (W64 (base_va + bias)) zs`
    ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[X64_BYTES_AT_INDEX] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[X64_W64_OFFSET_W64] THEN
    SUBGOAL_THEN `x64_prepared_memory f bias value sp mode input (x64_dmem d) (W64 ((base_va + bias) + i)) =
                  x64_origin f bias value sp input (x64_dmem d) (W64 ((base_va + bias) + i))` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_PREPARED_BELOW_UPPER THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
       [SUBGOAL_THEN `(base_va + bias) + i = (base_va + i) + bias` SUBST1_TAC THENL
         [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
          REWRITE_TAC[LT_ADD_RCANCEL] THEN MATCH_MP_TAC LTE_TRANS THEN
          EXISTS_TAC `base_va + LENGTH (zs:byte8 list)` THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
        FIRST_ASSUM ACCEPT_TAC];
      ONCE_REWRITE_TAC[GSYM X64_W64_OFFSET_W64] THEN FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_read_all_loaded (x64_prepared_memory f bias value sp mode input (x64_dmem d)) bias` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_READ_ALL_LOADED_FRAME THEN
    EXISTS_TAC `x64_origin f bias value sp input (x64_dmem d)` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* Run fallback -> close via Module 56 X64_MAIN_FALLBACK_TO_CLOSE *)
  MP_TAC (SPECL [`bias:num`; `sp:num`; `mode:word64`; `desc:word64`; `input:byte8 list`] X64_READ_MODEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `x64_read_path (x64_stat_one bias sp) (x64_malloc_two bias)
                  (x64_read_sample bias input) (x64_resize_sample bias) (x64_joint_close bias sp)
                  bias sp mode path desc input start_d` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_MAIN_FALLBACK_TO_CLOSE THEN
    EXISTS_TAC `x64_prepared_memory f bias value sp mode input (x64_dmem d)` THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
     [EXPAND_TAC "start_d" THEN MATCH_MP_TAC X64_PREPARED_FALLBACK THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC X64_ONE_REPORT THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC X64_TWO_BUFFER THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC X64_RESIZE_MODEL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC X64_CLOSE_MODEL THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* Upgrade x64_read_path with lower & upper frame preservation *)
  MP_TAC (SPECL [`bias:num`; `sp:num`; `mode:word64`; `path:word64`; `desc:word64`; `input:byte8 list`; `start_d:x64_data`]
    X64_BUFFERED_FRAME_AND_UPPER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* Strengthen the terminal continuation to run x64_region_path -> serial checker entry -> ABI + saved words + page! *)
  MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
  EXISTS_TAC `\u1. x64_pc u1 = W64 (2633328 + bias) /\
                   (?reply p size.
                      x64_terminates x64_read_step
                        (\u2. x64_pc u2 = W64 (2633376 + bias) /\
                              (?stop q.
                                 x64_terminates x64_read_step
                                   (\u3. x64_pc u3 = W64 (2633392 + bias) /\
                                         x64_stream_run (SUC (LENGTH input))
                                           (x64_read_sample bias input) (x64_resize_sample bias)
                                           bias sp mode desc input
                                           (x64_wanted (x64_low_reg reply RAX) size) (x64_regs stop RAX) []
                                           (x64_machine u3)
                                           (\result out.
                                              ?closed pc.
                                                x64_joint_close bias sp (MK_x64_state out (W64 (2633360 + bias))) (MK_x64_state closed pc) /\
                                                x64_close_frame bias sp out closed pc /\
                                                x64_bytes_at (x64_dmem closed) result input /\
                                                (?x. x64_load 8 (x64_dmem closed) (W64 (sp + 16)) = SOME x) /\
                                                result = x64_arena bias /\
                                                (!x. x64_outside_input bias sp input x \/ x64_upper sp x ==>
                                                     x64_dmem closed (W64 x) = x64_dmem start_d (W64 x))))
                                   (MK_x64_state stop q)))
                        (MK_x64_state reply p))` THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `reply:x64_data` (X_CHOOSE_THEN `p:word64` (X_CHOOSE_THEN `size:word64` ASSUME_TAC)))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`reply:x64_data`; `p:word64`; `size:word64`] THEN
  MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
  EXISTS_TAC `\u2. x64_pc u2 = W64 (2633376 + bias) /\
                   (?stop q.
                      x64_terminates x64_read_step
                        (\u3. x64_pc u3 = W64 (2633392 + bias) /\
                              x64_stream_run (SUC (LENGTH input))
                                (x64_read_sample bias input) (x64_resize_sample bias)
                                bias sp mode desc input
                                (x64_wanted (x64_low_reg reply RAX) size) (x64_regs stop RAX) []
                                (x64_machine u3)
                                (\result out.
                                   ?closed pc.
                                     x64_joint_close bias sp (MK_x64_state out (W64 (2633360 + bias))) (MK_x64_state closed pc) /\
                                     x64_close_frame bias sp out closed pc /\
                                     x64_bytes_at (x64_dmem closed) result input /\
                                     (?x. x64_load 8 (x64_dmem closed) (W64 (sp + 16)) = SOME x) /\
                                     result = x64_arena bias /\
                                     (!x. x64_outside_input bias sp input x \/ x64_upper sp x ==>
                                          x64_dmem closed (W64 x) = x64_dmem start_d (W64 x))))
                        (MK_x64_state stop q))` THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  X_GEN_TAC `u2:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `stop:x64_data` (X_CHOOSE_THEN `q:word64` ASSUME_TAC))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`stop:x64_data`; `q:word64`] THEN
  MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
  EXISTS_TAC `\u3. x64_pc u3 = W64 (2633392 + bias) /\
                   x64_stream_run (SUC (LENGTH input))
                     (x64_read_sample bias input) (x64_resize_sample bias)
                     bias sp mode desc input
                     (x64_wanted (x64_low_reg reply RAX) size) (x64_regs stop RAX) []
                     (x64_machine u3)
                     (\result out.
                        ?closed pc.
                          x64_joint_close bias sp (MK_x64_state out (W64 (2633360 + bias))) (MK_x64_state closed pc) /\
                          x64_close_frame bias sp out closed pc /\
                          x64_bytes_at (x64_dmem closed) result input /\
                          (?x. x64_load 8 (x64_dmem closed) (W64 (sp + 16)) = SOME x) /\
                          result = x64_arena bias /\
                          (!x. x64_outside_input bias sp input x \/ x64_upper sp x ==>
                               x64_dmem closed (W64 x) = x64_dmem start_d (W64 x)))` THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  X_GEN_TAC `u3:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  (* Note: at the terminal out of x64_stream_run, we also have x64_close_at_call and x64_located directly! *)
  SUBGOAL_THEN `!n cap ptr xs sent P Q.
      (!r o'. x64_close_at_call F bias sp mode desc (x64_used input) r o' /\
              x64_located bias sp r input /\ P r o' ==> Q r o') /\
      x64_stream_run n (x64_read_sample bias input) (x64_resize_sample bias) bias sp mode desc input cap ptr xs sent P ==>
      x64_stream_run n (x64_read_sample bias input) (x64_resize_sample bias) bias sp mode desc input cap ptr xs sent Q`
    (fun hstr ->
      MATCH_MP_TAC hstr THEN
      EXISTS_TAC `\result out.
        ?closed pc.
          x64_joint_close bias sp (MK_x64_state out (W64 (2633360 + bias))) (MK_x64_state closed pc) /\
          x64_close_frame bias sp out closed pc /\
          x64_bytes_at (x64_dmem closed) result input /\
          (?x. x64_load 8 (x64_dmem closed) (W64 (sp + 16)) = SOME x) /\
          result = x64_arena bias /\
          (!x. x64_outside_input bias sp input x \/ x64_upper sp x ==>
               x64_dmem closed (W64 x) = x64_dmem start_d (W64 x))` THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC]) THENL
   [INDUCT_TAC THEN REPEAT GEN_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THENL
     [UNDISCH_TAC `x64_stream_run 0 (x64_read_sample bias input) (x64_resize_sample bias) bias sp mode desc input cap ptr xs sent P` THEN
      REWRITE_TAC[x64_stream_run] THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `st0:x64_data` (X_CHOOSE_THEN `p0:word64` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      MAP_EVERY EXISTS_TAC [`st0:x64_data`; `p0:word64`] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
      EXISTS_TAC `\u. x64_pc u = W64 (2633360 + bias) /\
                      x64_close_at_call F bias sp mode desc (x64_used input) ptr (x64_machine u) /\
                      x64_dmem (x64_machine u) = x64_store 8 (x64_dmem st0) (W64 sp) (U64 (W64 (1498697 + bias))) /\
                      x64_bytes_at (x64_dmem (x64_machine u)) ptr input /\
                      x64_located bias sp ptr input /\
                      P ptr (x64_machine u)` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        FIRST_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      UNDISCH_TAC `x64_stream_run (SUC n) (x64_read_sample bias input) (x64_resize_sample bias) bias sp mode desc input cap ptr xs sent P` THEN
      ONCE_REWRITE_TAC[x64_stream_run] THEN
      DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
       [DISJ1_TAC THEN
        UNDISCH_TAC `x64_stream_run 0 (x64_read_sample bias input) (x64_resize_sample bias) bias sp mode desc input cap ptr xs sent P` THEN
        REWRITE_TAC[x64_stream_run] THEN
        DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `st0:x64_data` (X_CHOOSE_THEN `p0:word64` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        MAP_EVERY EXISTS_TAC [`st0:x64_data`; `p0:word64`] THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
        EXISTS_TAC `\u. x64_pc u = W64 (2633360 + bias) /\
                        x64_close_at_call F bias sp mode desc (x64_used input) ptr (x64_machine u) /\
                        x64_dmem (x64_machine u) = x64_store 8 (x64_dmem st0) (W64 sp) (U64 (W64 (1498697 + bias))) /\
                        x64_bytes_at (x64_dmem (x64_machine u)) ptr input /\
                        x64_located bias sp ptr input /\
                        P ptr (x64_machine u)` THEN
        CONJ_TAC THENL
         [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
          REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
          FIRST_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        DISJ2_TAC THEN
        FIRST_X_ASSUM (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `ys:byte8 list` (X_CHOOSE_THEN `st0:x64_data` (X_CHOOSE_THEN `p0:word64`
            (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC [`ys:byte8 list`; `st0:x64_data`; `p0:word64`] THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        FIRST_X_ASSUM (DISJ_CASES_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
         [DISJ1_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
          EXISTS_TAC `\u. x64_pc u = W64 (2633392 + bias) /\
                          x64_dmem (x64_machine u) = x64_store 8 (x64_dmem st0) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                          x64_stream_run n (x64_read_sample bias input) (x64_resize_sample bias) bias sp mode desc input cap ptr (APPEND xs ys) (x64_machine u) P` THEN
          CONJ_TAC THENL
           [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
            REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
            FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `P:word64->x64_data->bool` THEN
            CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC];
          DISJ2_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
          EXISTS_TAC `\u. x64_pc u = W64 (2633424 + bias) /\
                          x64_reallocation bias sp mode desc cap ptr (APPEND xs ys) (x64_machine u) /\
                          x64_dmem (x64_machine u) = x64_store 8 (x64_dmem st0) (W64 sp) (U64 (W64 (1498655 + bias))) /\
                          (?rep0 q0.
                             x64_resize_sample bias (MK_x64_state (x64_machine u) (W64 (2633424 + bias))) (MK_x64_state rep0 q0) /\
                             x64_grow_frame bias sp (x64_machine u) rep0 q0 /\
                             x64_grow_success sp cap (x64_machine u) rep0 /\
                             x64_terminates x64_read_step
                               (\v. x64_pc v = W64 (2633392 + bias) /\
                                    x64_dmem (x64_machine v) = x64_store 8 (x64_dmem rep0) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                                    x64_stream_run n (x64_read_sample bias input) (x64_resize_sample bias) bias sp mode desc input (w64_add cap cap) (x64_regs rep0 RAX) (APPEND xs ys) (x64_machine v) P)
                               (MK_x64_state rep0 q0))` THEN
          CONJ_TAC THENL
           [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN
            DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
              (X_CHOOSE_THEN `rep0:x64_data` (X_CHOOSE_THEN `q0:word64`
                (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))))) THEN
            REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
            MAP_EVERY EXISTS_TAC [`rep0:x64_data`; `q0:word64`] THEN
            REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
            MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
            EXISTS_TAC `\v. x64_pc v = W64 (2633392 + bias) /\
                            x64_dmem (x64_machine v) = x64_store 8 (x64_dmem rep0) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                            x64_stream_run n (x64_read_sample bias input) (x64_resize_sample bias) bias sp mode desc input (w64_add cap cap) (x64_regs rep0 RAX) (APPEND xs ys) (x64_machine v) P` THEN
            CONJ_TAC THENL
             [X_GEN_TAC `v:x64_state` THEN BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
              REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
              FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `P:word64->x64_data->bool` THEN
              CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
              FIRST_ASSUM ACCEPT_TAC];
            FIRST_ASSUM ACCEPT_TAC]]]];
    (* Now connect closed -> region_path -> serial checker entry -> ABI + saved words + page! *)
    X_GEN_TAC `result:word64` THEN X_GEN_TAC `out:x64_data` THEN BETA_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `closed:x64_data` (X_CHOOSE_THEN `pc:word64`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))))))))) THEN
    MAP_EVERY EXISTS_TAC [`closed:x64_data`; `pc:word64`] THEN
    (* Transport x64_region_code_all from x64_origin -> start_d -> closed -> out! *)
    SUBGOAL_THEN `x64_region_code_all (x64_dmem out) bias` ASSUME_TAC THENL
     [MATCH_MP_TAC X64_REGION_CODE_ALL_FRAME THEN
      EXISTS_TAC `x64_origin f bias value sp input (x64_dmem d)` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REPEAT GEN_TAC THEN REWRITE_TAC[X64_BYTES_AT_INDEX] THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `x64_dmem out (w64_offset (W64 (base_va + bias)) i) =
                    x64_dmem closed (w64_offset (W64 (base_va + bias)) i)` SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN
        MP_TAC (REWRITE_RULE[x64_close_frame; x64_ret_frame] (ASSUME `x64_close_frame bias sp out closed pc`)) THEN
        DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (fun hret ->
          REWRITE_TAC[X64_W64_OFFSET_W64] THEN
          SUBGOAL_THEN `(base_va + bias) + i = (base_va + i) + bias` SUBST1_TAC THENL
           [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w)); ALL_TAC] THEN
          MATCH_MP_TAC hret THEN EXISTS_TAC `0` THEN CONJ_TAC THENL
           [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `base_va + LENGTH (zs:byte8 list)` THEN
            ASM_REWRITE_TAC[LT_ADD_LCANCEL];
            CONV_TAC NUM_REDUCE_CONV])))) (K ALL_TAC));
        ALL_TAC] THEN
      REWRITE_TAC[X64_W64_OFFSET_W64] THEN
      SUBGOAL_THEN `x64_outside_input bias sp input ((base_va + bias) + i)` ASSUME_TAC THENL
       [REWRITE_TAC[x64_outside_input] THEN
        SUBGOAL_THEN `(base_va + bias) + i < 2642696 + bias` ASSUME_TAC THENL
         [SUBGOAL_THEN `(base_va + bias) + i = (base_va + i) + bias` SUBST1_TAC THENL
           [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
            REWRITE_TAC[LT_ADD_RCANCEL] THEN MATCH_MP_TAC LTE_TRANS THEN
            EXISTS_TAC `base_va + LENGTH (zs:byte8 list)` THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
          ALL_TAC] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN `x64_dmem closed (W64 ((base_va + bias) + i)) =
                    x64_dmem start_d (W64 ((base_va + bias) + i))` SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      EXPAND_TAC "start_d" THEN REWRITE_TAC[x64_prepared_data; X64_DMEM_SET_MEM] THEN
      SUBGOAL_THEN `x64_prepared_memory f bias value sp mode input (x64_dmem d) (W64 ((base_va + bias) + i)) =
                    x64_origin f bias value sp input (x64_dmem d) (W64 ((base_va + bias) + i))` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_PREPARED_BELOW_UPPER THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
        MP_TAC (REWRITE_RULE[x64_outside_input] (ASSUME `x64_outside_input bias sp input ((base_va + bias) + i)`)) THEN
        DISCH_THEN (ACCEPT_TAC o CONJUNCT1);
        ONCE_REWRITE_TAC[GSYM X64_W64_OFFSET_W64] THEN FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    (* Run X64_MAIN_REGION_FROM_BUFFER and strengthen its terminal continuation *)
    MP_TAC (SPECL [`x64_page_map bias sp (LENGTH (input:byte8 list))`; `x64_redirect bias`;
                   `bias:num`; `sp:num`; `mode:word64`; `desc:word64`; `x64_arena bias`; `input:byte8 list`;
                   `out:x64_data`; `closed:x64_data`; `pc:word64`] X64_MAIN_REGION_FROM_BUFFER) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
       [MATCH_MP_TAC X64_PAGE_MAP_MODEL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_ACCEPT_TAC X64_HINT_MODEL];
      ALL_TAC] THEN
    REWRITE_TAC[x64_region_path] THEN DISCH_TAC THEN
    MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
    EXISTS_TAC `\u1. x64_pc u1 = W64 (2633344 + bias) /\
                     x64_region_request bias sp mode (x64_used input) (x64_arena bias) (x64_machine u1) /\
                     x64_dmem (x64_machine u1) = x64_region_stores bias sp (x64_dmem closed) /\
                     x64_bytes_at (x64_dmem (x64_machine u1)) (x64_arena bias) input /\
                     (?reply q base.
                        x64_page_map bias sp (LENGTH input) (MK_x64_state (x64_machine u1) (W64 (2633344 + bias))) (MK_x64_state reply q) /\
                        x64_region_frame bias sp (x64_machine u1) reply q /\
                        x64_regs reply RAX = W64 base /\
                        x64_region_layout bias sp (x64_arena bias) input base /\
                        x64_prefix_frame (x64_arena bias) input (x64_dmem (x64_machine u1)) (x64_dmem reply) /\
                        x64_terminates x64_caller_step
                          (\u2. x64_pc u2 = W64 (1498752 + bias) /\
                                x64_loop_input sp mode (x64_used input) (x64_arena bias) (W64 base) (x64_machine u2) /\
                                x64_dmem (x64_machine u2) = x64_store 8 (x64_dmem reply) (W64 (sp + 8)) (U64 (W64 base)) /\
                                x64_bytes_at (x64_dmem (x64_machine u2)) (x64_arena bias) input /\
                                (?first final.
                                   x64_terminates x64_caller_step
                                     (\v. v = MK_x64_state first (W64 (2633440 + bias)))
                                     (MK_x64_state (x64_machine u2) (W64 (1498752 + bias))) /\
                                   x64_loop_visits (x64_redirect bias) bias base 180 0 (x64_machine u2) first final /\
                                   x64_loop_kept (x64_machine u2) final /\
                                   x64_bytes_at (x64_dmem final) (x64_arena bias) input /\
                                    x64_issued_checker bias sp mode (x64_used input) (x64_arena bias) base final))
                          (MK_x64_state reply q))` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    X_GEN_TAC `r1:x64_state` THEN BETA_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `rrep:x64_data` (X_CHOOSE_THEN `rq:word64` (X_CHOOSE_THEN `base:num`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))))))))) THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    MAP_EVERY EXISTS_TAC [`rrep:x64_data`; `rq:word64`; `base:num`] THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    (* Deduce base = x64_placed bias input and x64_dmem rrep = x64_ensure (x64_dmem (x64_machine r1)) (sp + 8) *)
    MP_TAC (REWRITE_RULE[x64_page_map; LET_DEF; LET_END_DEF; x64_pc; x64_machine; injectivity "x64_state"]
      (ASSUME `x64_page_map bias sp (LENGTH (input:byte8 list)) (MK_x64_state (x64_machine r1) (W64 (2633344 + bias))) (MK_x64_state rrep rq)`)) THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
    SUBGOAL_THEN `x64_regs (x64_machine r1) R15 = x64_arena bias` ASSUME_TAC THENL
     [MP_TAC (REWRITE_RULE[x64_region_request] (ASSUME `x64_region_request bias sp mode (x64_used input) (x64_arena bias) (x64_machine r1)`)) THEN
      DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_page_pick bias (x64_regs (x64_machine r1) R15) (LENGTH (input:byte8 list)) = x64_placed bias input` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[x64_page_pick; x64_placed] THEN
      MP_TAC (SPECL [`bias:num`; `sp:num`] X64_ARENA_U64) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC (SPEC `2642696 + bias` X64_PAGE_CEIL_BOUNDS) THEN REWRITE_TAC[GSYM x64_near_page] THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
      SUBGOAL_THEN `~(x64_near_page bias + x64_region_size <= 2642696 + bias)` (fun h -> REWRITE_TAC[h]) THEN
      REWRITE_TAC[NOT_LE] THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `x64_near_page bias` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        GEN_REWRITE_TAC LAND_CONV [GSYM ADD_0] THEN REWRITE_TAC[LT_ADD_LCANCEL; x64_region_size] THEN
        CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    SUBGOAL_THEN `base = x64_placed bias input` ASSUME_TAC THENL
     [UNDISCH_TAC `x64_regs rrep RAX = W64 base` THEN
      ASM_REWRITE_TAC[x64_answer; X64_REGS_SET_REG; X64_REGS_SET_MEM; W64_EQ_IFF; U64_W64] THEN
      SUBGOAL_THEN `base < WORD64_MOD` ASSUME_TAC THENL
       [MP_TAC (REWRITE_RULE[x64_region_layout] (ASSUME `x64_region_layout bias sp (x64_arena bias) input base`)) THEN
        DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
        MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
         [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `base + x64_region_size` THEN ASM_REWRITE_TAC[LE_ADD];
          MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 248` THEN ASM_REWRITE_TAC[LE_ADD]];
        ALL_TAC] THEN
      SUBGOAL_THEN `x64_placed bias input < WORD64_MOD` ASSUME_TAC THENL
       [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
         [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x64_placed bias input + x64_region_size` THEN ASM_REWRITE_TAC[LE_ADD];
          MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 248` THEN ASM_REWRITE_TAC[LE_ADD]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MOD_LT] THEN DISCH_THEN (ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
    EXISTS_TAC `\u2. x64_pc u2 = W64 (1498752 + bias) /\
                     x64_loop_input sp mode (x64_used input) (x64_arena bias) (W64 base) (x64_machine u2) /\
                     x64_dmem (x64_machine u2) = x64_store 8 (x64_dmem rrep) (W64 (sp + 8)) (U64 (W64 base)) /\
                     x64_bytes_at (x64_dmem (x64_machine u2)) (x64_arena bias) input /\
                     (?first final.
                        x64_terminates x64_caller_step
                          (\v. v = MK_x64_state first (W64 (2633440 + bias)))
                          (MK_x64_state (x64_machine u2) (W64 (1498752 + bias))) /\
                        x64_loop_visits (x64_redirect bias) bias base 180 0 (x64_machine u2) first final /\
                        x64_loop_kept (x64_machine u2) final /\
                        x64_bytes_at (x64_dmem final) (x64_arena bias) input /\
                        x64_issued_checker bias sp mode (x64_used input) (x64_arena bias) base final)` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    X_GEN_TAC `r2:x64_state` THEN BETA_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `first:x64_data` (X_CHOOSE_THEN `final:x64_data`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))))))) THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    MAP_EVERY EXISTS_TAC [`first:x64_data`; `final:x64_data`] THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    (* Extract serial entry from x64_issued_checker using x64_sequential_mode mode *)
    MP_TAC (REWRITE_RULE[x64_issued_checker]
      (ASSUME `x64_issued_checker bias sp mode (x64_used input) (x64_arena bias) base final`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN (X_CHOOSE_THEN `entry:x64_data` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
    EXISTS_TAC `entry:x64_data` THEN
    (* Prove memory frame from closed -> entry for both x < sp and x64_upper sp x *)
    SUBGOAL_THEN `!x. x < sp \/ x64_upper sp x ==> x64_dmem entry (W64 x) = x64_dmem closed (W64 x)` ASSUME_TAC THENL
     [X_GEN_TAC `x:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `x64_dmem entry (W64 x) = x64_dmem final (W64 x)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC X64_LOCAL_OR_UPPER_STORE THEN EXISTS_TAC `sp:num` THEN
        ASM_REWRITE_TAC[LE_REFL; LE_ADD]; ALL_TAC] THEN
      SUBGOAL_THEN `x64_dmem final (W64 x) = x64_dmem (x64_machine r2) (W64 x)` SUBST1_TAC THENL
       [MP_TAC (REWRITE_RULE[x64_loop_kept] (ASSUME `x64_loop_kept (x64_machine r2) final`)) THEN
        DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (fun hsame ->
          MATCH_MP_TAC hsame)))) THEN
        MP_TAC (REWRITE_RULE[x64_loop_input] (ASSUME `x64_loop_input sp mode (x64_used input) (x64_arena bias) (W64 base) (x64_machine r2)`)) THEN
        DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))) THEN
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[X64_W64_OFFSET_W64] THEN
        DISCH_THEN (fun heq ->
          MP_TAC (AP_TERM `U64` heq) THEN REWRITE_TAC[U64_W64] THEN
          MP_TAC (REWRITE_RULE[x64_stack_top] (ASSUME `x64_stack_top sp`)) THEN DISCH_TAC THEN
          SUBGOAL_THEN `sp + j < WORD64_MOD` ASSUME_TAC THENL
           [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN CONJ_TAC THENL
             [REWRITE_TAC[LT_ADD_LCANCEL] THEN MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `8` THEN
              ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
              FIRST_ASSUM ACCEPT_TAC];
            ALL_TAC] THEN
          SUBGOAL_THEN `x < WORD64_MOD` ASSUME_TAC THENL
           [DISJ_CASES_TAC (ASSUME `x < sp \/ x64_upper sp x`) THENL
             [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN CONJ_TAC THENL
               [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[LE_ADD];
                FIRST_ASSUM ACCEPT_TAC];
              MP_TAC (REWRITE_RULE[x64_upper] (ASSUME `x64_upper sp x`)) THEN
              DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC) THEN
              MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
            ALL_TAC] THEN
          ASM_SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
          DISJ_CASES_TAC (ASSUME `x < sp \/ x64_upper sp x`) THENL
           [SUBGOAL_THEN `x < sp + j` MP_TAC THENL
             [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[LE_ADD];
              ASM_REWRITE_TAC[LT_REFL]];
            MP_TAC (REWRITE_RULE[x64_upper] (ASSUME `x64_upper sp x`)) THEN
            DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
            SUBGOAL_THEN `sp + j < x` MP_TAC THENL
             [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp + 336` THEN CONJ_TAC THENL
               [REWRITE_TAC[LT_ADD_LCANCEL] THEN MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `8` THEN
                ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                FIRST_ASSUM ACCEPT_TAC];
              ASM_REWRITE_TAC[LT_REFL]]]);
        ALL_TAC] THEN
      ASM_REWRITE_TAC[x64_answer; X64_DMEM_SET_REG; X64_DMEM_SET_MEM; x64_region_stores] THEN
      SUBGOAL_THEN `x64_store 8 (x64_ensure (x64_store 8 (x64_store 8 (x64_dmem closed) (W64 (sp + 16)) (U64 (W64 x64_region_size))) (W64 sp) (U64 (W64 (1498738 + bias)))) (sp + 8)) (W64 (sp + 8)) (U64 (W64 (x64_placed bias input))) (W64 x) =
                    x64_ensure (x64_store 8 (x64_store 8 (x64_dmem closed) (W64 (sp + 16)) (U64 (W64 x64_region_size))) (W64 sp) (U64 (W64 (1498738 + bias)))) (sp + 8) (W64 x)` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_LOCAL_OR_UPPER_STORE THEN EXISTS_TAC `sp:num` THEN
        ASM_REWRITE_TAC[LE_ADD; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      SUBGOAL_THEN `x64_ensure (x64_store 8 (x64_store 8 (x64_dmem closed) (W64 (sp + 16)) (U64 (W64 x64_region_size))) (W64 sp) (U64 (W64 (1498738 + bias)))) (sp + 8) (W64 x) =
                    x64_store 8 (x64_store 8 (x64_dmem closed) (W64 (sp + 16)) (U64 (W64 x64_region_size))) (W64 sp) (U64 (W64 (1498738 + bias))) (W64 x)` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_LOCAL_OR_UPPER_ENSURE THEN EXISTS_TAC `sp:num` THEN
        ASM_REWRITE_TAC[LE_ADD; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      SUBGOAL_THEN `x64_store 8 (x64_store 8 (x64_dmem closed) (W64 (sp + 16)) (U64 (W64 x64_region_size))) (W64 sp) (U64 (W64 (1498738 + bias))) (W64 x) =
                    x64_store 8 (x64_dmem closed) (W64 (sp + 16)) (U64 (W64 x64_region_size)) (W64 x)` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_LOCAL_OR_UPPER_STORE THEN EXISTS_TAC `sp:num` THEN
        ASM_REWRITE_TAC[LE_REFL; LE_ADD]; ALL_TAC] THEN
      MATCH_MP_TAC X64_LOCAL_OR_UPPER_STORE THEN EXISTS_TAC `sp:num` THEN
      ASM_REWRITE_TAC[LE_ADD; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    (* Establish x64_tracks, x64_bytes_at entry input, x64_buffered_abi, x64_caller_words, page alignment, loaded image, saves_writable! *)
    SUBGOAL_THEN `x64_tracks f bias value sp input (x64_dmem d) entry` ASSUME_TAC THENL
     [REWRITE_TAC[x64_tracks] THEN X_GEN_TAC `x:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `x < sp` ASSUME_TAC THENL
       [MP_TAC (REWRITE_RULE[x64_outside_input] (ASSUME `x64_outside_input bias sp input x`)) THEN
        DISCH_THEN (ACCEPT_TAC o CONJUNCT1); ALL_TAC] THEN
      SUBGOAL_THEN `x64_dmem entry (W64 x) = x64_dmem closed (W64 x)` SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `x64_dmem closed (W64 x) = x64_dmem start_d (W64 x)` SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      EXPAND_TAC "start_d" THEN REWRITE_TAC[x64_prepared_data; X64_DMEM_SET_MEM] THEN
      MATCH_MP_TAC X64_PREPARED_BELOW_UPPER THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_bytes_at (x64_dmem entry) (x64_arena bias) input` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC X64_STACK_STORE_BYTES THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 48` THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
        MP_TAC (REWRITE_RULE[x64_located] (ASSUME `x64_located bias sp (x64_arena bias) input`)) THEN
        DISCH_THEN (ACCEPT_TAC o CONJUNCT2);
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_buffered_abi bias sp input pins text entry` ASSUME_TAC THENL
     [MATCH_MP_TAC X64_MAIN_BUFFERED_ABI THEN
      MAP_EVERY EXISTS_TAC [`f:elf_file`; `value:num->word64`; `mode:word64`; `x64_dmem d`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_caller_words sp rs target (x64_dmem entry)` ASSUME_TAC THENL
     [MATCH_MP_TAC X64_MOVE_WORDS THEN EXISTS_TAC `x64_dmem d` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `x:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `x64_dmem entry (W64 x) = x64_dmem closed (W64 x)` SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `x64_dmem closed (W64 x) = x64_dmem start_d (W64 x)` SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      EXPAND_TAC "start_d" THEN REWRITE_TAC[x64_prepared_data; X64_DMEM_SET_MEM] THEN
      MATCH_MP_TAC X64_PREPARED_UPPER THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `U64 (x64_regs entry R8) = x64_placed bias input` ASSUME_TAC THENL
     [MP_TAC (REWRITE_RULE[x64_call_args] (ASSUME `x64_call_args bias sp mode (x64_used input) (x64_arena bias) (W64 (x64_placed bias input)) (x64_return_pc bias) entry`)) THEN
      DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      ASM_REWRITE_TAC[U64_W64] THEN MATCH_MP_TAC MOD_LT THEN
      MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x64_placed bias input + x64_region_size` THEN ASM_REWRITE_TAC[LE_ADD];
        MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 248` THEN ASM_REWRITE_TAC[LE_ADD]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_REWRITE_TAC[X64_PLACED_ALIGNED];
      MP_TAC (REWRITE_RULE[x64_call_args] (ASSUME `x64_call_args bias sp mode (x64_used input) (x64_arena bias) (W64 (x64_placed bias input)) (x64_return_pc bias) entry`)) THEN
      DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN FIRST_ASSUM ACCEPT_TAC;
      (* x64_loaded_image for .text *)
      REWRITE_TAC[x64_loaded_image; x64_text_image] THEN
      X_GEN_TAC `addr:word64` THEN X_GEN_TAC `v:byte8` THEN
      COND_CASES_TAC THENL [REWRITE_TAC[distinctness "option"]; ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `1500476 + bias <= U64 addr` ASSUME_TAC THENL
       [UNDISCH_TAC `~(U64 addr < 1500476 + bias)` THEN REWRITE_TAC[NOT_LT] THEN DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `U64 addr - (1500476 + bias) < LENGTH (text:byte8 list) /\
                    EL (U64 addr - (1500476 + bias)) text = v` (CONJUNCTS_THEN ASSUME_TAC) THENL
       [UNDISCH_TAC `elf_nth (text:byte8 list) (U64 addr - (1500476 + bias)) = SOME (v:byte8)` THEN
        REWRITE_TAC[ELF_NTH_SOME_IFF] THEN DISCH_THEN ACCEPT_TAC;
        ALL_TAC] THEN
      MP_TAC (REWRITE_RULE[x64_buffered_abi; X64_BYTES_AT_INDEX] (ASSUME `x64_buffered_abi bias sp input pins text entry`)) THEN
      DISCH_THEN (CONJUNCTS_THEN2 (fun htxt ->
        MP_TAC (SPEC `U64 addr - (1500476 + bias)` htxt) THEN ASM_REWRITE_TAC[X64_W64_OFFSET_W64] THEN
        SUBGOAL_THEN `(1500476 + bias) + (U64 addr - (1500476 + bias)) = U64 addr` SUBST1_TAC THENL
         [GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[W64_U64] THEN DISCH_THEN ACCEPT_TAC]) (K ALL_TAC));
      (* x64_saves_writable (x64_dmem entry) sp *)
      REWRITE_TAC[x64_saves_writable; x64_owned] THEN X_GEN_TAC `k:num` THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      MP_TAC (REWRITE_RULE[x64_caller_words; X64_BYTES_AT_INDEX; X64_LEN_SAVED_WORDS]
        (ASSUME `x64_caller_words sp rs target (x64_dmem entry)`)) THEN
      DISCH_THEN (CONJUNCTS_THEN2 (fun hbytes ->
        SUBGOAL_THEN `k - (sp + 336) < 48` ASSUME_TAC THENL
         [SUBGOAL_THEN `(sp + 336) + (k - (sp + 336)) < (sp + 336) + 48` MP_TAC THENL
           [SUBGOAL_THEN `(sp + 336) + (k - (sp + 336)) = k` SUBST1_TAC THENL
             [GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC;
              SUBGOAL_THEN `(sp + 336) + 48 = sp + 384` SUBST1_TAC THENL
               [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
                FIRST_ASSUM ACCEPT_TAC]];
            REWRITE_TAC[LT_ADD_LCANCEL] THEN DISCH_THEN ACCEPT_TAC];
          ALL_TAC] THEN
        EXISTS_TAC `EL (k - (sp + 336)) (x64_saved_words rs)` THEN
        MP_TAC (SPEC `k - (sp + 336)` hbytes) THEN ASM_REWRITE_TAC[X64_W64_OFFSET_W64] THEN
        SUBGOAL_THEN `(sp + 336) + (k - (sp + 336)) = k` SUBST1_TAC THENL
         [GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN ACCEPT_TAC]) (K ALL_TAC))]]);;

(* ========================================================================= *)
(* Summary banner & kernel audit                                             *)
(* ========================================================================= *)
let x64_numeric_main_buffered_abi_theorems = [
  "X64_LEN_OUT_RETURN_ACCEPT", X64_LEN_OUT_RETURN_ACCEPT;
  "X64_ELF_EMBEDDED_RETURN_ACCEPT", X64_ELF_EMBEDDED_RETURN_ACCEPT;
  "X64_ELF_EMBEDDED_CHECKER_TEXT", X64_ELF_EMBEDDED_CHECKER_TEXT;
  "X64_STORE8_UNTOUCHED", X64_STORE8_UNTOUCHED;
  "X64_ENSURE_UNTOUCHED", X64_ENSURE_UNTOUCHED;
  "X64_ENSURE_LOCAL_DISJOINT", X64_ENSURE_LOCAL_DISJOINT;
  "X64_ENSURE_CLOSE_FRAME", X64_ENSURE_CLOSE_FRAME;
  "X64_OUTSIDE_CALL", X64_OUTSIDE_CALL;
  "X64_STACK_STORE_BYTES", X64_STACK_STORE_BYTES;
  "X64_ENSURE_PREFIX_FRAME", X64_ENSURE_PREFIX_FRAME;
  "X64_INJECTED", X64_INJECTED;
  "X64_INJECT_OUTSIDE", X64_INJECT_OUTSIDE;
  "X64_ARENA_U64", X64_ARENA_U64;
  "X64_SAMPLE_COPY", X64_SAMPLE_COPY;
  "X64_READ_MODEL", X64_READ_MODEL;
  "X64_RESIZE_MODEL", X64_RESIZE_MODEL;
  "X64_PAGE_CEIL_BOUNDS", X64_PAGE_CEIL_BOUNDS;
  "X64_PAGE_CEIL_ALIGNED", X64_PAGE_CEIL_ALIGNED;
  "X64_PLACED_BOUNDS", X64_PLACED_BOUNDS;
  "X64_PLACED_ALIGNED", X64_PLACED_ALIGNED;
  "X64_ONE_REPORT", X64_ONE_REPORT;
  "X64_REPORT_CAPACITY", X64_REPORT_CAPACITY;
  "X64_TWO_BUFFER", X64_TWO_BUFFER;
  "X64_CLOSE_MODEL", X64_CLOSE_MODEL;
  "X64_CHOOSE_PAGE", X64_CHOOSE_PAGE;
  "X64_PAGE_MAP_MODEL", X64_PAGE_MAP_MODEL;
  "X64_HINT_MODEL", X64_HINT_MODEL;
  "X64_REGION_CODE_ALL_FRAME", X64_REGION_CODE_ALL_FRAME;
  "X64_REGION_CODE_ALL_RET_FRAME", X64_REGION_CODE_ALL_RET_FRAME;
  "X64_MAIN_REGION_FROM_BUFFER", X64_MAIN_REGION_FROM_BUFFER;
  "X64_LEN_SAVED_WORDS", X64_LEN_SAVED_WORDS;
  "X64_LOCAL_OR_UPPER_STORE", X64_LOCAL_OR_UPPER_STORE;
  "X64_LOCAL_OR_UPPER_ENSURE", X64_LOCAL_OR_UPPER_ENSURE;
  "X64_DELIVERED_FRAME_UPPER", X64_DELIVERED_FRAME_UPPER;
  "X64_STREAM_FRAME_AND_UPPER", X64_STREAM_FRAME_AND_UPPER;
  "X64_BUFFERED_FRAME_AND_UPPER", X64_BUFFERED_FRAME_AND_UPPER;
  "X64_PREPARED_BELOW_UPPER", X64_PREPARED_BELOW_UPPER;
  "X64_PREPARED_UPPER", X64_PREPARED_UPPER;
  "X64_PREPARED_FALLBACK", X64_PREPARED_FALLBACK;
  "X64_TRACKED_SLICE", X64_TRACKED_SLICE;
  "X64_TRACKED_ZERO", X64_TRACKED_ZERO;
  "X64_MOVE_WORDS", X64_MOVE_WORDS;
  "X64_MAIN_BUFFERED_ABI", X64_MAIN_BUFFERED_ABI;
  "X64_ORIGIN_LOADED_ALL", X64_ORIGIN_LOADED_ALL;
  "X64_MAIN_SAVED_ABI_PAGE", X64_MAIN_SAVED_ABI_PAGE
];;

let () =
  List.iter (fun (name, th) ->
    if hyp th <> [] then failwith ("non-empty hyp in " ^ name);
    Printf.printf "[X64 NUMERIC MAIN BUFFERED ABI VERIFIED] %s\n%!" name)
    x64_numeric_main_buffered_abi_theorems;
  Printf.printf "[X64 NUMERIC MAIN BUFFERED ABI AUDIT PASS] count=%d axioms=%d\n%!"
    (List.length x64_numeric_main_buffered_abi_theorems)
    (List.length (axioms ()));;
