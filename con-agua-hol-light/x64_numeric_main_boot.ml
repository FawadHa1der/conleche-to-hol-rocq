(* ========================================================================= *)
(* x64_numeric_main_boot.ml: Faithful HOL Light port of                      *)
(* `X64MainJointFrame.v`, `X64MainBootStack.v`, and `X64MainBootFrame.v`     *)
(* plus the concrete end-to-end `main` boot-to-`open@PLT` capstone over      *)
(* genuine fixed-width `word64`/`byte8` and the concrete x86-64 byte machine.*)
(*                                                                           *)
(* Proves:                                                                   *)
(*   - Part 1 (`X64MainJointFrame.v`): local stack seeding (`x64_seed`,      *)
(*     `x64_ensure`), `X64_SEED_READ`, `X64_ENSURE_READ`,                    *)
(*     `X64_SEED_LOCAL_DISJOINT`, `X64_SEED_PRESERVES_BELOW`,                *)
(*     `X64_SEED_RET_FRAME`.                                                 *)
(*   - Part 2 (`X64MainBootStack.v`): concrete `main`-ABI boot stack         *)
(*     `x64_args_memory` / `x64_boot_initial` with `argc = 2`,               *)
(*     `argv = ["a", "a", NULL]`, 48-byte writable callee-save region,       *)
(*     `X64_BOOT_PATHNAME` (`"a\0"` at `sp + 432`), `X64_BOOT_FILLED`        *)
(*     (all 440 stack bytes owned), and `X64_BOOT_ARGUMENTS` establishing    *)
(*     every precondition of `main`'s prologue and CLI dispatcher.           *)
(*   - Part 3 (`X64MainBootFrame.v` & Boot-to-`open@PLT` Capstone):          *)
(*     - `X64_BOOT_FILENAME_NOT_JOBS`: concrete `x64_compare_n 7` proves     *)
(*       `"a\0"` does NOT equal `"--jobs="` (`97 <> 45`, `SOME XCmpGt`)!     *)
(*     - `X64_BOOT_MAIN_TO_STRNCMP`: starting directly at `main` entry       *)
(*       `1498256 + bias` on the concrete boot stack -> 16-step execution    *)
(*       of `6x PUSH`, `SUB RSP, 328`, `argc >= 2` check, `argv[1]` load ->  *)
(*       `strncmp@PLT` (`2633280 + bias`) with `RDI = "a"`, `RSI = "--jobs="`,*)
(*       `RDX = 7`, and concrete `x64_compare_n 7 ... = SOME XCmpGt`!        *)
(*     - `X64_BOOT_MAIN_STRNCMP_TO_OPEN`: composing with `strncmp` return    *)
(*       (`X64_COMPARISON_RESULT_IFF` -> `low RAX <> 0`) -> 2-arg path       *)
(*       (`X64_MAIN_ROUTE_WITHOUT_OPTION`) -> **`open@PLT` (`2633312 + bias`)**)
(*       with `RDI = "a"`, `RSI = 0` (`O_RDONLY`), `RAX = 0`, `R12 = "a"`,   *)
(*       `RBX = 0`, return PC `1498378 + bias`!                              *)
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
open X64_memory_frames;;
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
open X64_numeric_output_plt;;
open X64_numeric_output_tagged;;
open X64_numeric_main_prologue;;
open X64_numeric_main_loops;;
open X64_numeric_main_argv_strtol;;

(* ------------------------------------------------------------------------- *)
(* Part 1: `X64MainJointFrame.v` — Local Stack Seeding & Frame Preservation  *)
(* ------------------------------------------------------------------------- *)
let x64_stack_room = new_definition
 `x64_stack_room (bias:num) (sp:num) <=>
    2642696 + bias <= sp /\ sp + 248 < WORD64_MOD`;;

let x64_seed = new_definition
 `x64_seed (m:word64->byte8 option) (x:num) (v:word64) : word64->byte8 option =
    x64_store 8 m (W64 x) (U64 v)`;;

let x64_ensure = new_definition
 `x64_ensure (m:word64->byte8 option) (x:num) : word64->byte8 option =
    match x64_load 8 m (W64 x) with
    | SOME v -> m
    | NONE -> x64_seed m x (W64 0)`;;

let x64_answer = new_definition
 `x64_answer (req:x64_data) (m:word64->byte8 option) (res:word64) : x64_data =
    x64_set_reg (x64_set_mem req m) RAX res`;;

let X64_SEED_READ = prove
 (`!m x v. x64_load 8 (x64_seed m x v) (W64 x) = SOME (U64 v)`,
  REWRITE_TAC[x64_seed; X64_LOAD_STORE_WORD]);;

let X64_ENSURE_READ = prove
 (`!m x. ?v. x64_load 8 (x64_ensure m x) (W64 x) = SOME v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_ensure] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `v:num` ASSUME_TAC)
    (ISPEC `x64_load 8 m (W64 x)` X64_OPTION_CASES) THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `U64 (W64 0)` THEN REWRITE_TAC[X64_SEED_READ];
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `v:num` THEN REFL_TAC]);;

let X64_SEED_UNTOUCHED = prove
 (`!x y m v.
     x + 8 < WORD64_MOD /\ y < WORD64_MOD /\ (x + 8 <= y \/ y < x) ==>
     x64_seed m x v (W64 y) = m (W64 y)`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[x64_seed] THEN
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

let X64_SEED_LOCAL_DISJOINT = prove
 (`!x y m v.
     x + 8 < WORD64_MOD /\ y + 8 < WORD64_MOD /\ (x + 8 <= y \/ y + 8 <= x) ==>
     x64_load 8 (x64_seed m x v) (W64 y) = x64_load 8 m (W64 y)`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_LOAD_EXT THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[X64_W64_OFFSET_W64] THEN
  MATCH_MP_TAC X64_SEED_UNTOUCHED THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `y + 8` THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL];
    DISJ_CASES_TAC (ASSUME `x + 8 <= y \/ y + 8 <= x`) THENL
     [DISJ1_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `y:num` THEN
      ASM_REWRITE_TAC[LE_ADD];
      DISJ2_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `y + 8` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL]]]);;

let X64_SEED_PRESERVES_OWNED = prove
 (`!m x v q. x64_owned m q ==> x64_owned (x64_seed m x v) q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_seed; x64_owned] THEN
  DISCH_THEN (X_CHOOSE_THEN `b:byte8` ASSUME_TAC) THEN
  MATCH_MP_TAC X64_STORE_PRESERVES_OWNED THEN EXISTS_TAC `b:byte8` THEN
  FIRST_ASSUM ACCEPT_TAC);;

let X64_SEED_RET_FRAME = prove
 (`!bias sp req x v res.
     x64_stack_room bias sp /\
     sp + 8 <= x /\ x <= sp + 240 /\
     x64_regs req RSP = W64 sp /\
     x64_bytes_at (x64_dmem req) (W64 (1499878 + bias)) x64_out_return_accept ==>
     x64_ret_frame bias req (x64_answer req (x64_seed (x64_dmem req) x v) res)
       (W64 (1499878 + bias))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_stack_room; x64_ret_frame; x64_answer] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `x + 8 < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 248` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `sp + 248 = (sp + 240) + 8` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[LE_ADD_RCANCEL]];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `2642696 + bias <= x` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp + 8` THEN ASM_REWRITE_TAC[LE_ADD]];
    ALL_TAC] THEN
  REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_MEM; X64_REGS_SET_REG; X64_REGS_SET_MEM;
              distinctness "reg16"] THEN
  REPEAT CONJ_TAC THENL
   [(* Return opcode 0xc3 at 1499878 + bias preserved *)
    REWRITE_TAC[x64_out_return_accept; x64_bytes_at] THEN
    SUBGOAL_THEN `x64_seed (x64_dmem req) x v (W64 (1499878 + bias)) =
                  x64_dmem req (W64 (1499878 + bias))` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_SEED_UNTOUCHED THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `x + 8` THEN CONJ_TAC THENL
         [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
           [REWRITE_TAC[LT_ADD_RCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
            MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x:num` THEN ASM_REWRITE_TAC[LE_ADD]];
          FIRST_ASSUM ACCEPT_TAC];
        DISJ2_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
         [REWRITE_TAC[LT_ADD_RCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
          FIRST_ASSUM ACCEPT_TAC]];
      MP_TAC (ASSUME `x64_bytes_at (x64_dmem req) (W64 (1499878 + bias)) x64_out_return_accept`) THEN
      REWRITE_TAC[x64_out_return_accept; x64_bytes_at]];
    (* Return stack word at [sp .. sp+8) preserved *)
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[X64_W64_OFFSET_W64] THEN
    MATCH_MP_TAC X64_SEED_UNTOUCHED THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 248` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 8` THEN
        ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
        FIRST_ASSUM ACCEPT_TAC];
      DISJ2_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp + 8` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
    (* ELF image bytes at a + bias (a < 2642696) preserved *)
    X_GEN_TAC `a:num` THEN X_GEN_TAC `pos:num` THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MATCH_MP_TAC X64_SEED_UNTOUCHED THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `x + 8` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[LT_ADD_RCANCEL];
          MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x:num` THEN ASM_REWRITE_TAC[LE_ADD]];
        FIRST_ASSUM ACCEPT_TAC];
      DISJ2_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN
      ASM_REWRITE_TAC[LT_ADD_RCANCEL]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: `X64MainBootStack.v` — Concrete `main`-ABI Boot Stack `"a"`       *)
(* ------------------------------------------------------------------------- *)
let x64_wide_stack = new_definition
 `x64_wide_stack (sp:num) <=> sp + 440 < WORD64_MOD`;;

let x64_boot_filename = new_definition
 `x64_boot_filename (sp:num) : word64 = W64 (sp + 432)`;;

let x64_boot_name = new_definition
 `x64_boot_name (sp:num) (m:word64->byte8 option) <=>
    m (x64_boot_filename sp) = SOME (B8 97) /\
    m (W64 (sp + 433)) = SOME (B8 0)`;;

let x64_boot_stack = new_definition
 `x64_boot_stack (sp:num) (old:word64->byte8 option) (q:word64) : byte8 option =
    if sp <= U64 q /\ U64 q < sp + 440 then
      match old q with
      | SOME x -> SOME x
      | NONE -> SOME (B8 0)
    else old q`;;

let x64_args_memory = new_definition
 `x64_args_memory (sp:num) (target:word64) (old:word64->byte8 option) : word64->byte8 option =
    x64_seed
      (x64_seed
        (x64_seed
          (x64_seed
            (x64_seed (x64_boot_stack sp old) (sp + 432) (W64 97))
            (sp + 416) (W64 0))
          (sp + 408) (x64_boot_filename sp))
        (sp + 400) (x64_boot_filename sp))
      (sp + 384) target`;;

let x64_boot_initial = new_definition
 `x64_boot_initial (sp:num) (target:word64) (d:x64_data) : x64_data =
    x64_set_mem
      (x64_set_reg
        (x64_set_reg
          (x64_set_reg d RSP (W64 (sp + 384)))
          RDI (W64 2))
        RSI (W64 (sp + 400)))
      (x64_args_memory sp target (x64_dmem d))`;;

let x64_boot_arguments_at = new_definition
 `x64_boot_arguments_at (sp:num) (target:word64) (d:x64_data) <=>
    x64_regs d RSP = W64 (sp + 384) /\
    x64_incoming_return sp (x64_dmem d) target /\
    x64_saves_writable (x64_dmem d) sp /\
    x64_low_reg d RDI = 2 /\
    x64_regs d RSI = W64 (sp + 400) /\
    x64_load 8 (x64_dmem d) (W64 (sp + 408)) = SOME (U64 (x64_boot_filename sp)) /\
    x64_boot_name sp (x64_dmem d) /\
    (?v. x64_load 8 (x64_dmem d) (W64 sp) = SOME v) /\
    (?v. x64_load 8 (x64_dmem d) (W64 (sp + 40)) = SOME v)`;;

let X64_BOOT_PATHNAME = prove
 (`!sp target old.
     x64_wide_stack sp ==> x64_boot_name sp (x64_args_memory sp target old)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_wide_stack; x64_boot_name; x64_boot_filename; x64_args_memory] THEN
  DISCH_TAC THEN
  let step_untouched =
    MATCH_MP_TAC X64_SEED_UNTOUCHED THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 440` THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
        FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 440` THEN CONJ_TAC THENL
       [REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
        FIRST_ASSUM ACCEPT_TAC];
      DISJ1_TAC THEN REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV] in
  let peel4 =
    SUBGOAL_THEN
      `!m x y v. x + 8 < WORD64_MOD /\ y < WORD64_MOD /\ x + 8 <= y ==> x64_seed m x v (W64 y) = m (W64 y)`
      (K ALL_TAC) in
  let _ = (step_untouched, peel4) in
  SUBGOAL_THEN
    `x64_seed (x64_boot_stack sp old) (sp + 432) (W64 97) (W64 (sp + 432)) = SOME (B8 97) /\
     x64_seed (x64_boot_stack sp old) (sp + 432) (W64 97) (W64 (sp + 433)) = SOME (B8 0)`
    (CONJUNCTS_THEN ASSUME_TAC) THENL
   [REWRITE_TAC[x64_seed; U64_W64] THEN
    SUBGOAL_THEN `97 MOD WORD64_MOD = 97` SUBST1_TAC THENL
     [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM W64_OFFSET_0] THEN
      SUBGOAL_THEN `0 < 8 /\ 8 <= WORD64_MOD` (fun h -> REWRITE_TAC[MATCH_MP X64_STORE_AT h]) THENL
       [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[x64_byte_at]];
      SUBGOAL_THEN `W64 (sp + 433) = w64_offset (W64 (sp + 432)) 1` SUBST1_TAC THENL
       [REWRITE_TAC[X64_W64_OFFSET_W64; GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN
        AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
        ALL_TAC] THEN
      SUBGOAL_THEN `1 < 8 /\ 8 <= WORD64_MOD` (fun h -> REWRITE_TAC[MATCH_MP X64_STORE_AT h]) THENL
       [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[num_CONV `1`; x64_byte_at] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
        REFL_TAC]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* sp + 432 *)
    TRANS_TAC EQ_TRANS `x64_seed (x64_seed (x64_seed (x64_seed (x64_boot_stack sp old) (sp + 432) (W64 97)) (sp + 416) (W64 0)) (sp + 408) (W64 (sp + 432))) (sp + 400) (W64 (sp + 432)) (W64 (sp + 432))` THEN
    CONJ_TAC THENL [step_untouched; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `x64_seed (x64_seed (x64_seed (x64_boot_stack sp old) (sp + 432) (W64 97)) (sp + 416) (W64 0)) (sp + 408) (W64 (sp + 432)) (W64 (sp + 432))` THEN
    CONJ_TAC THENL [step_untouched; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `x64_seed (x64_seed (x64_boot_stack sp old) (sp + 432) (W64 97)) (sp + 416) (W64 0) (W64 (sp + 432))` THEN
    CONJ_TAC THENL [step_untouched; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `x64_seed (x64_boot_stack sp old) (sp + 432) (W64 97) (W64 (sp + 432))` THEN
    CONJ_TAC THENL [step_untouched; FIRST_ASSUM ACCEPT_TAC];
    (* sp + 433 *)
    TRANS_TAC EQ_TRANS `x64_seed (x64_seed (x64_seed (x64_seed (x64_boot_stack sp old) (sp + 432) (W64 97)) (sp + 416) (W64 0)) (sp + 408) (W64 (sp + 432))) (sp + 400) (W64 (sp + 432)) (W64 (sp + 433))` THEN
    CONJ_TAC THENL [step_untouched; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `x64_seed (x64_seed (x64_seed (x64_boot_stack sp old) (sp + 432) (W64 97)) (sp + 416) (W64 0)) (sp + 408) (W64 (sp + 432)) (W64 (sp + 433))` THEN
    CONJ_TAC THENL [step_untouched; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `x64_seed (x64_seed (x64_boot_stack sp old) (sp + 432) (W64 97)) (sp + 416) (W64 0) (W64 (sp + 433))` THEN
    CONJ_TAC THENL [step_untouched; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `x64_seed (x64_boot_stack sp old) (sp + 432) (W64 97) (W64 (sp + 433))` THEN
    CONJ_TAC THENL [step_untouched; FIRST_ASSUM ACCEPT_TAC]]);;

let X64_BOOT_FILLED = prove
 (`!sp old target x.
     x64_wide_stack sp /\ sp <= x /\ x < sp + 440 ==>
     x64_owned (x64_args_memory sp target old) (W64 x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_wide_stack; x64_args_memory] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_SEED_PRESERVES_OWNED THEN
  MATCH_MP_TAC X64_SEED_PRESERVES_OWNED THEN
  MATCH_MP_TAC X64_SEED_PRESERVES_OWNED THEN
  MATCH_MP_TAC X64_SEED_PRESERVES_OWNED THEN
  MATCH_MP_TAC X64_SEED_PRESERVES_OWNED THEN
  REWRITE_TAC[x64_owned; x64_boot_stack; U64_W64] THEN
  SUBGOAL_THEN `x < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 440` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:byte8` ASSUME_TAC)
    (ISPEC `(old:word64->byte8 option) (W64 x)` X64_OPTION_CASES) THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `B8 0` THEN REFL_TAC;
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `b:byte8` THEN REFL_TAC]);;

let X64_BOOT_OUTSIDE_STACK = prove
 (`!sp target old q.
     x64_wide_stack sp /\ U64 q < sp ==>
     x64_args_memory sp target old q = old q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_wide_stack; x64_args_memory] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM W64_U64] THEN
  let peel_below =
    MATCH_MP_TAC X64_SEED_UNTOUCHED THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 440` THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
        FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[U64_LT];
      DISJ2_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN
      ASM_REWRITE_TAC[LE_ADD]] in
  TRANS_TAC EQ_TRANS `x64_seed (x64_seed (x64_seed (x64_seed (x64_boot_stack sp old) (sp + 432) (W64 97)) (sp + 416) (W64 0)) (sp + 408) (x64_boot_filename sp)) (sp + 400) (x64_boot_filename sp) (W64 (U64 q))` THEN
  CONJ_TAC THENL [peel_below; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `x64_seed (x64_seed (x64_seed (x64_boot_stack sp old) (sp + 432) (W64 97)) (sp + 416) (W64 0)) (sp + 408) (x64_boot_filename sp) (W64 (U64 q))` THEN
  CONJ_TAC THENL [peel_below; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `x64_seed (x64_seed (x64_boot_stack sp old) (sp + 432) (W64 97)) (sp + 416) (W64 0) (W64 (U64 q))` THEN
  CONJ_TAC THENL [peel_below; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `x64_seed (x64_boot_stack sp old) (sp + 432) (W64 97) (W64 (U64 q))` THEN
  CONJ_TAC THENL [peel_below; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `x64_boot_stack sp old (W64 (U64 q))` THEN
  CONJ_TAC THENL [peel_below; ALL_TAC] THEN
  REWRITE_TAC[W64_U64; x64_boot_stack] THEN
  SUBGOAL_THEN `sp <= U64 q <=> F` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[NOT_LE]; REWRITE_TAC[]]);;

(* Main theorem of `X64MainBootStack.v`: concrete initial state satisfies full `main` ABI! *)
let X64_BOOT_ARGUMENTS = prove
 (`!sp target d.
     x64_wide_stack sp ==>
     let first = x64_boot_initial sp target d in
     x64_boot_arguments_at sp target first /\
     x64_load 8 (x64_dmem first) (W64 (sp + 400)) = SOME (U64 (x64_boot_filename sp)) /\
     x64_load 8 (x64_dmem first) (W64 (sp + 416)) = SOME (U64 (W64 0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[x64_boot_arguments_at; x64_boot_initial; x64_incoming_return;
              x64_saves_writable; x64_low_reg; x64_lo32;
              X64_DMEM_SET_MEM; X64_DMEM_SET_REG; X64_REGS_SET_MEM; X64_REGS_SET_REG;
              distinctness "reg16"] THEN
  let peel_disjoint =
    MATCH_MP_TAC X64_SEED_LOCAL_DISJOINT THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 440` THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
        MP_TAC (ASSUME `x64_wide_stack sp`) THEN REWRITE_TAC[x64_wide_stack]];
      MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 440` THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
        MP_TAC (ASSUME `x64_wide_stack sp`) THEN REWRITE_TAC[x64_wide_stack]];
      DISJ1_TAC THEN REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV] in
  REPEAT CONJ_TAC THENL
   [(* incoming return at sp + 384 *)
    REWRITE_TAC[x64_args_memory; X64_SEED_READ];
    (* saves_writable [sp+336 .. sp+384) *)
    X_GEN_TAC `x:num` THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MATCH_MP_TAC X64_BOOT_FILLED THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp + 336` THEN ASM_REWRITE_TAC[LE_ADD];
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 384` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
    (* low_reg RDI = 2 *)
    REWRITE_TAC[U64_W64; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    (* argv[1] at sp + 408 = filename sp *)
    REWRITE_TAC[x64_args_memory] THEN
    TRANS_TAC EQ_TRANS `x64_load 8 (x64_seed (x64_seed (x64_seed (x64_seed (x64_boot_stack sp (x64_dmem d)) (sp + 432) (W64 97)) (sp + 416) (W64 0)) (sp + 408) (x64_boot_filename sp)) (sp + 400) (x64_boot_filename sp)) (W64 (sp + 408))` THEN
    CONJ_TAC THENL [peel_disjoint; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `x64_load 8 (x64_seed (x64_seed (x64_seed (x64_boot_stack sp (x64_dmem d)) (sp + 432) (W64 97)) (sp + 416) (W64 0)) (sp + 408) (x64_boot_filename sp)) (W64 (sp + 408))` THEN
    CONJ_TAC THENL [peel_disjoint; REWRITE_TAC[X64_SEED_READ]];
    (* boot_name "a\0" *)
    MATCH_MP_TAC X64_BOOT_PATHNAME THEN FIRST_ASSUM ACCEPT_TAC;
    (* load 8 at sp is owned *)
    REWRITE_TAC[X64_LOAD_OWNED] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[X64_W64_OFFSET_W64] THEN MATCH_MP_TAC X64_BOOT_FILLED THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[LE_ADD];
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 8` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
    (* load 8 at sp + 40 is owned *)
    REWRITE_TAC[X64_LOAD_OWNED] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[X64_W64_OFFSET_W64] THEN MATCH_MP_TAC X64_BOOT_FILLED THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp + 40` THEN REWRITE_TAC[LE_ADD];
      REWRITE_TAC[GSYM ADD_ASSOC; LT_ADD_LCANCEL] THEN
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `40 + 8` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
    (* argv[0] at sp + 400 = filename sp *)
    REWRITE_TAC[x64_args_memory] THEN
    TRANS_TAC EQ_TRANS `x64_load 8 (x64_seed (x64_seed (x64_seed (x64_seed (x64_boot_stack sp (x64_dmem d)) (sp + 432) (W64 97)) (sp + 416) (W64 0)) (sp + 408) (x64_boot_filename sp)) (sp + 400) (x64_boot_filename sp)) (W64 (sp + 400))` THEN
    CONJ_TAC THENL [peel_disjoint; REWRITE_TAC[X64_SEED_READ]];
    (* argv[2] at sp + 416 = NULL *)
    REWRITE_TAC[x64_args_memory] THEN
    TRANS_TAC EQ_TRANS `x64_load 8 (x64_seed (x64_seed (x64_seed (x64_seed (x64_boot_stack sp (x64_dmem d)) (sp + 432) (W64 97)) (sp + 416) (W64 0)) (sp + 408) (x64_boot_filename sp)) (sp + 400) (x64_boot_filename sp)) (W64 (sp + 416))` THEN
    CONJ_TAC THENL [peel_disjoint; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `x64_load 8 (x64_seed (x64_seed (x64_seed (x64_boot_stack sp (x64_dmem d)) (sp + 432) (W64 97)) (sp + 416) (W64 0)) (sp + 408) (x64_boot_filename sp)) (W64 (sp + 416))` THEN
    CONJ_TAC THENL [peel_disjoint; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `x64_load 8 (x64_seed (x64_seed (x64_boot_stack sp (x64_dmem d)) (sp + 432) (W64 97)) (sp + 416) (W64 0)) (W64 (sp + 416))` THEN
    CONJ_TAC THENL [peel_disjoint; REWRITE_TAC[X64_SEED_READ]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: Concrete `"a"` vs `"--jobs="` & End-to-End Boot -> `open@PLT`     *)
(* ------------------------------------------------------------------------- *)
let X64_BOOT_FILENAME_NOT_JOBS = prove
 (`!m bias sp.
     x64_boot_name sp m /\ x64_jobs_at m bias ==>
     x64_compare_n 7 m (x64_boot_filename sp) (W64 (3764 + bias)) = SOME XCmpGt`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_boot_name; x64_jobs_at; x64_jobs_text; MAP; x64_bytes_at] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `7 = SUC 6` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[x64_compare_n] THEN ASM_REWRITE_TAC[U8_B8; BYTE8_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_BOOT_STACK_PRESERVES_BYTES_BELOW = prove
 (`!sp target old bias a xs.
     x64_wide_stack sp /\
     2642696 + bias <= sp /\
     a + LENGTH xs <= 2642696 /\
     x64_bytes_at old (W64 (a + bias)) xs ==>
     x64_bytes_at (x64_args_memory sp target old) (W64 (a + bias)) xs`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SPEC_TAC (`a:num`, `a:num`) THEN SPEC_TAC (`xs:byte8 list`, `xs:byte8 list`) THEN
  LIST_INDUCT_TAC THEN X_GEN_TAC `a:num` THEN REWRITE_TAC[x64_bytes_at; LENGTH] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `a + bias < sp` ASSUME_TAC THENL
   [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
     [REWRITE_TAC[LT_ADD_RCANCEL] THEN
      MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `a + LENGTH (t:byte8 list)` THEN CONJ_TAC THENL
       [REWRITE_TAC[LE_ADD];
        MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `a + SUC (LENGTH (t:byte8 list))` THEN CONJ_TAC THENL
         [REWRITE_TAC[ADD_CLAUSES; LT_SUC_LE; LE_REFL]; FIRST_ASSUM ACCEPT_TAC]];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `a + bias < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 440` THEN CONJ_TAC THENL
       [REWRITE_TAC[LE_ADD]; MP_TAC (ASSUME `x64_wide_stack sp`) THEN REWRITE_TAC[x64_wide_stack]]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `x64_args_memory sp target old (W64 (a + bias)) = old (W64 (a + bias))` SUBST1_TAC THENL
     [MATCH_MP_TAC X64_BOOT_OUTSIDE_STACK THEN ASM_REWRITE_TAC[U64_W64] THEN
      ASM_SIMP_TAC[MOD_LT];
      FIRST_ASSUM ACCEPT_TAC];
    SUBGOAL_THEN `w64_add (W64 (a + bias)) (W64 1) = W64 ((a + 1) + bias)` SUBST1_TAC THENL
     [REWRITE_TAC[W64_ADD_W64] THEN AP_TERM_TAC THEN W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [SUBGOAL_THEN `(a + 1) + LENGTH (t:byte8 list) = a + SUC (LENGTH t)` SUBST1_TAC THENL
         [REWRITE_TAC[ADD1; GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC ADD_SYM;
          FIRST_ASSUM ACCEPT_TAC];
        UNDISCH_TAC `x64_bytes_at old (w64_add (W64 (a + bias)) (W64 1)) t` THEN
        SUBGOAL_THEN `w64_add (W64 (a + bias)) (W64 1) = W64 ((a + 1) + bias)` SUBST1_TAC THENL
         [REWRITE_TAC[W64_ADD_W64] THEN AP_TERM_TAC THEN W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
          DISCH_THEN ACCEPT_TAC]]]]);;

(* ========================================================================= *)
(* GRAND CONCRETE `main` BOOT -> `strncmp@PLT` -> `open@PLT` CAPSTONE:       *)
(* Starting at `main` entry (`1498256 + bias`) with concrete `x64_boot_initial`*)
(* (`argc = 2`, `argv = ["a", "a", NULL]`):                                  *)
(*   1. Executes all 16 concrete instructions of `main` prologue + CLI check *)
(*      to `strncmp@PLT` (`2633280 + bias`) with `RDI = "a"`,                *)
(*      `RSI = "--jobs="`, `RDX = 7`, and concrete `x64_compare_n 7 = XCmpGt`*)
(*   2. For ANY `strncmp` return state `stop` satisfying `x64_compare_frame` *)
(*      and `x64_comparison_result` (which forces `low stop RAX <> 0` since  *)
(*      `"a"` <> `"--jobs="`), executes 11 more concrete instructions from   *)
(*      `RET` through `XOR EBX,EBX`, `TEST EAX,EAX`, `JNE`, `CMP EBP,2`,     *)
(*      `JNE`, `MOV R12,[R14+8]`, `MOV RDI,R12`, `XOR ESI,ESI`, `XOR EAX,EAX`*)
(*      -> `CALL open@PLT` (`2633312 + bias`) with `RDI = "a"`, `RSI = 0`,   *)
(*      `RAX = 0`, `R12 = "a"`, `RBX = 0`, return PC `1498378 + bias`!!      *)
(* ========================================================================= *)
let X64_BOOT_MAIN_TO_OPEN_CAPSTONE = prove
 (`!bias sp target d stop p.
     2642696 + bias <= sp /\
     x64_wide_stack sp /\
     x64_bytes_at (x64_dmem d) (x64_main_pc bias) x64_main_prologue /\
     x64_argv_at (x64_dmem d) bias /\
     x64_jobs_at (x64_dmem d) bias /\
     x64_option_at (x64_dmem d) bias /\
     x64_path_at (x64_dmem d) bias ==>
     let first = x64_boot_initial sp target d in
     x64_terminates x64_output_step
       (\s. ?after.
              s = MK_x64_state
                    (x64_call_state (x64_compare_args bias (x64_argv_checked after) (x64_boot_filename sp))
                       (W64 (1498311 + bias)))
                    (W64 (2633280 + bias)) /\
              x64_regs (x64_machine s) RDI = x64_boot_filename sp /\
              x64_regs (x64_machine s) RSI = W64 (3764 + bias) /\
              x64_regs (x64_machine s) RDX = W64 7 /\
              x64_regs (x64_machine s) RSP = W64 sp /\
              x64_regs (x64_machine s) RBP = W64 2 /\
              x64_regs (x64_machine s) R14 = W64 (sp + 400) /\
              x64_regs (x64_machine s) R15 = x64_boot_filename sp /\
              x64_load 8 (x64_dmem (x64_machine s)) (W64 sp) = SOME (U64 (W64 (1498311 + bias))) /\
              x64_compare_n 7 (x64_dmem (x64_machine s))
                (x64_regs (x64_machine s) RDI) (x64_regs (x64_machine s) RSI) = SOME XCmpGt /\
              (x64_compare_frame bias (x64_machine s) stop p /\
               x64_comparison_result (x64_machine s) stop /\
               x64_load 8 (x64_dmem stop) (W64 (sp + 408)) = SOME (U64 (x64_boot_filename sp)) ==>
               x64_terminates x64_argv_step
                 (\u. x64_pc u = W64 (2633312 + bias) /\
                      x64_open_request bias sp (W64 0) (x64_boot_filename sp) (x64_machine u) /\
                      x64_dmem (x64_machine u) =
                        x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498378 + bias))))
                 (MK_x64_state stop p)))
       (MK_x64_state first (x64_main_pc bias))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  MP_TAC (SPECL [`sp:num`; `target:word64`; `d:x64_data`] X64_BOOT_ARGUMENTS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[x64_boot_arguments_at] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  ABBREV_TAC `first = x64_boot_initial sp target d` THEN
  SUBGOAL_THEN `sp + 392 < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 440` THEN CONJ_TAC THENL
     [REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
      MP_TAC (ASSUME `x64_wide_stack sp`) THEN REWRITE_TAC[x64_wide_stack]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x64_argc_lt_2 (x64_regs first RDI))` ASSUME_TAC THENL
   [MP_TAC (ASSUME `x64_low_reg first RDI = 2`) THEN
    REWRITE_TAC[x64_low_reg; x64_argc_lt_2] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_bytes_at (x64_dmem first) (x64_main_pc bias) x64_main_prologue /\
                x64_argv_at (x64_dmem first) bias /\
                x64_jobs_at (x64_dmem first) bias /\
                x64_option_at (x64_dmem first) bias /\
                x64_path_at (x64_dmem first) bias`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [EXPAND_TAC "first" THEN
    REWRITE_TAC[x64_boot_initial; X64_DMEM_SET_MEM; x64_main_pc; x64_argv_at;
                x64_jobs_at; x64_option_at; x64_path_at] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC X64_BOOT_STACK_PRESERVES_BYTES_BELOW THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
     [REWRITE_TAC[X64_LEN_MAIN_PROLOGUE] THEN CONV_TAC NUM_REDUCE_CONV;
      MP_TAC (ASSUME `x64_bytes_at (x64_dmem d) (x64_main_pc bias) x64_main_prologue`) THEN
      REWRITE_TAC[x64_main_pc];
      REWRITE_TAC[X64_LEN_ARGV_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
      MP_TAC (ASSUME `x64_argv_at (x64_dmem d) bias`) THEN REWRITE_TAC[x64_argv_at];
      REWRITE_TAC[X64_LEN_JOBS_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
      MP_TAC (ASSUME `x64_jobs_at (x64_dmem d) bias`) THEN REWRITE_TAC[x64_jobs_at];
      REWRITE_TAC[X64_LEN_OPTION_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
      MP_TAC (ASSUME `x64_option_at (x64_dmem d) bias`) THEN REWRITE_TAC[x64_option_at];
      REWRITE_TAC[X64_LEN_PATH_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
      MP_TAC (ASSUME `x64_path_at (x64_dmem d) bias`) THEN REWRITE_TAC[x64_path_at]];
    ALL_TAC] THEN
  UNDISCH_TAC `?v. x64_load 8 (x64_dmem first) (W64 sp) = SOME v` THEN
  DISCH_THEN (X_CHOOSE_THEN `slotOld:num` ASSUME_TAC) THEN
  (* Stage 1: 7-step concrete main prologue *)
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC
    `\s. ?after.
       s = MK_x64_state after (x64_setup_pc bias) /\
       x64_regs after RSP = W64 (sp + 8) /\
       (!r. ~(r = RSP) ==> x64_regs after r = x64_regs first r) /\
       x64_retained_saves sp (x64_dmem first) (x64_dmem after)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_OUTPUT_TERMINATES_LIFT THEN
    MATCH_MP_TAC (SPECL [`bias:num`; `sp:num`; `target:word64`; `first:x64_data`]
      X64_NUMERIC_MAIN_PROLOGUE_EXEC) THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `after:x64_data` THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    BETA_TAC THEN EXISTS_TAC `after:x64_data` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s1:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (X_CHOOSE_THEN `after:x64_data`
    (CONJUNCTS_THEN2 SUBST1_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  (* Helper: retained_saves preserves any byte at W64 k with k < sp \/ sp+384 <= k < sp+440 *)
  SUBGOAL_THEN `!k. (k < sp \/ (sp + 384 <= k /\ k < sp + 440)) ==>
                    x64_dmem after (W64 k) = x64_dmem first (W64 k)` ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MP_TAC (REWRITE_RULE[x64_retained_saves; x64_outside_saves]
      (ASSUME `x64_retained_saves sp (x64_dmem first) (x64_dmem after)`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `sn:num` THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    DISCH_THEN (fun heq ->
      MP_TAC (AP_TERM `U64` heq) THEN REWRITE_TAC[U64_W64] THEN
      SUBGOAL_THEN `k < WORD64_MOD` ASSUME_TAC THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 440` THEN CONJ_TAC THENL
         [DISJ_CASES_TAC (ASSUME `k < sp \/ sp + 384 <= k /\ k < sp + 440`) THENL
           [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[LE_ADD];
            ASM_REWRITE_TAC[]];
          MP_TAC (ASSUME `x64_wide_stack sp`) THEN REWRITE_TAC[x64_wide_stack]];
        ALL_TAC] THEN
      SUBGOAL_THEN `sn < WORD64_MOD` ASSUME_TAC THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 384` THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN
          ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
      DISJ_CASES_TAC (ASSUME `k < sp \/ sp + 384 <= k /\ k < sp + 440`) THENL
       [SUBGOAL_THEN `k < sn` MP_TAC THENL
         [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp + 336` THEN ASM_REWRITE_TAC[LE_ADD]];
          ASM_REWRITE_TAC[LT_REFL]];
        SUBGOAL_THEN `sn < k` MP_TAC THENL
         [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp + 384` THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[LT_REFL]]]);
    ALL_TAC] THEN
  (* Helper: bytes_at below 2642696 preserved from first to after *)
  SUBGOAL_THEN
    `!base_va xs.
       x64_bytes_at (x64_dmem first) (W64 (base_va + bias)) xs /\
       base_va + LENGTH xs <= 2642696 ==>
       x64_bytes_at (x64_dmem after) (W64 (base_va + bias)) xs` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[X64_BYTES_AT_INDEX] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    X_GEN_TAC `ci:num` THEN DISCH_TAC THEN
    REWRITE_TAC[X64_W64_OFFSET_W64] THEN
    SUBGOAL_THEN `x64_dmem after (W64 ((base_va + bias) + ci)) =
                  x64_dmem first (W64 ((base_va + bias) + ci))` SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN DISJ1_TAC THEN
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
       [SUBGOAL_THEN `(base_va + bias) + ci = (base_va + ci) + bias` SUBST1_TAC THENL
         [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
          REWRITE_TAC[LT_ADD_RCANCEL] THEN MATCH_MP_TAC LTE_TRANS THEN
          EXISTS_TAC `base_va + LENGTH (xs:byte8 list)` THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
        FIRST_ASSUM ACCEPT_TAC];
      FIRST_X_ASSUM (MP_TAC o SPEC `ci:num`) THEN ASM_REWRITE_TAC[X64_W64_OFFSET_W64]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_regs after RDI = x64_regs first RDI /\ x64_regs after RSI = x64_regs first RSI`
    (CONJUNCTS_THEN ASSUME_TAC) THENL
   [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[distinctness "reg16"]; ALL_TAC] THEN
  SUBGOAL_THEN `x64_call_sp after = W64 sp` ASSUME_TAC THENL
   [REWRITE_TAC[x64_call_sp] THEN ASM_REWRITE_TAC[X64_W64_SUB_8]; ALL_TAC] THEN
  SUBGOAL_THEN `x64_argv_at (x64_dmem after) bias /\
                x64_jobs_at (x64_dmem after) bias /\
                x64_option_at (x64_dmem after) bias /\
                x64_path_at (x64_dmem after) bias`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x64_argv_at] THEN FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC (ASSUME `x64_argv_at (x64_dmem first) bias`) THEN REWRITE_TAC[x64_argv_at];
        REWRITE_TAC[X64_LEN_ARGV_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
      REWRITE_TAC[x64_jobs_at] THEN FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC (ASSUME `x64_jobs_at (x64_dmem first) bias`) THEN REWRITE_TAC[x64_jobs_at];
        REWRITE_TAC[X64_LEN_JOBS_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
      REWRITE_TAC[x64_option_at] THEN FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC (ASSUME `x64_option_at (x64_dmem first) bias`) THEN REWRITE_TAC[x64_option_at];
        REWRITE_TAC[X64_LEN_OPTION_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
      REWRITE_TAC[x64_path_at] THEN FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC (ASSUME `x64_path_at (x64_dmem first) bias`) THEN REWRITE_TAC[x64_path_at];
        REWRITE_TAC[X64_LEN_PATH_TEXT] THEN CONV_TAC NUM_REDUCE_CONV]];
    ALL_TAC] THEN
  (* Stage 2: 9-step argv check & CALL strncmp@PLT *)
  MATCH_MP_TAC (SPECL [`bias:num`; `after:x64_data`; `x64_boot_filename sp`; `slotOld:num`]
    X64_MAIN_ARGV_REQUEST) THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[X64_W64_OFFSET_W64] THEN
    SUBGOAL_THEN `(sp + 400) + 8 = sp + 408` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `x64_load 8 (x64_dmem after) (W64 (sp + 408)) = x64_load 8 (x64_dmem first) (W64 (sp + 408))`
      SUBST1_TAC THENL
     [MATCH_MP_TAC X64_LOAD_EXT THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[X64_W64_OFFSET_W64] THEN FIRST_ASSUM MATCH_MP_TAC THEN DISJ2_TAC THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `408` THEN
        CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[LE_ADD]];
        REWRITE_TAC[GSYM ADD_ASSOC; LT_ADD_LCANCEL] THEN MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `408 + 8` THEN
        ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
      FIRST_ASSUM ACCEPT_TAC];
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `x64_load 8 (x64_dmem after) (W64 sp) = x64_load 8 (x64_dmem first) (W64 sp)`
      SUBST1_TAC THENL
     [MATCH_MP_TAC X64_LOAD_EXT THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[X64_W64_OFFSET_W64] THEN
      MP_TAC (REWRITE_RULE[x64_retained_saves; x64_outside_saves]
        (ASSUME `x64_retained_saves sp (x64_dmem first) (x64_dmem after)`)) THEN
      DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `sn:num` THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      DISCH_THEN (fun heq ->
        MP_TAC (AP_TERM `U64` heq) THEN REWRITE_TAC[U64_W64] THEN
        SUBGOAL_THEN `sp + i < WORD64_MOD` ASSUME_TAC THENL
         [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN CONJ_TAC THENL
           [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 8` THEN
            ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
            FIRST_ASSUM ACCEPT_TAC];
          ALL_TAC] THEN
        SUBGOAL_THEN `sn < WORD64_MOD` ASSUME_TAC THENL
         [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 384` THEN CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN
            ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
          ALL_TAC] THEN
        ASM_SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
        SUBGOAL_THEN `sp + i < sn` MP_TAC THENL
         [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp + 336` THEN CONJ_TAC THENL
           [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 8` THEN
            ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
            FIRST_ASSUM ACCEPT_TAC];
          ASM_REWRITE_TAC[LT_REFL]]);
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* Discharge postcondition at strncmp@PLT & compose with 2-arg path to open@PLT! *)
  BETA_TAC THEN EXISTS_TAC `after:x64_data` THEN REWRITE_TAC[x64_machine] THEN
  ABBREV_TAC `sent = x64_call_state (x64_compare_args bias (x64_argv_checked after) (x64_boot_filename sp)) (W64 (1498311 + bias))` THEN
  SUBGOAL_THEN
    `x64_regs sent RDI = x64_boot_filename sp /\
     x64_regs sent RSI = W64 (3764 + bias) /\
     x64_regs sent RDX = W64 7 /\
     x64_regs sent RSP = W64 sp /\
     x64_regs sent RBP = W64 2 /\
     x64_regs sent R14 = W64 (sp + 400) /\
     x64_regs sent R15 = x64_boot_filename sp /\
     x64_dmem sent = x64_store 8 (x64_dmem after) (W64 sp) (U64 (W64 (1498311 + bias))) /\
     x64_load 8 (x64_dmem sent) (W64 sp) = SOME (U64 (W64 (1498311 + bias)))`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [EXPAND_TAC "sent" THEN
    REWRITE_TAC[x64_call_state; x64_compare_args; x64_argv_checked; x64_saved_count;
                LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM; X64_REGS_SET_FLAGS;
                X64_DMEM_SET_REG; X64_DMEM_SET_MEM; X64_DMEM_SET_FLAGS;
                x64_call_sp; distinctness "reg16"] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN ASM_REWRITE_TAC[X64_LOAD_STORE_WORD] THEN
    MP_TAC (ASSUME `x64_low_reg first RDI = 2`) THEN REWRITE_TAC[x64_low_reg] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_jobs_at (x64_dmem sent) bias /\
                x64_option_at (x64_dmem sent) bias /\
                x64_path_at (x64_dmem sent) bias`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[x64_jobs_at; x64_option_at; x64_path_at] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
     [MP_TAC (ASSUME `x64_jobs_at (x64_dmem after) bias`) THEN REWRITE_TAC[x64_jobs_at];
      REWRITE_TAC[X64_LEN_JOBS_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN CONJ_TAC THENL
       [REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC];
      MP_TAC (ASSUME `x64_option_at (x64_dmem after) bias`) THEN REWRITE_TAC[x64_option_at];
      REWRITE_TAC[X64_LEN_OPTION_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN CONJ_TAC THENL
       [REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC];
      MP_TAC (ASSUME `x64_path_at (x64_dmem after) bias`) THEN REWRITE_TAC[x64_path_at];
      REWRITE_TAC[X64_LEN_PATH_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN CONJ_TAC THENL
       [REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_boot_name sp (x64_dmem sent)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[x64_boot_name; x64_boot_filename] THEN
    MP_TAC (ASSUME `x64_boot_name sp (x64_dmem first)`) THEN
    REWRITE_TAC[x64_boot_name; x64_boot_filename] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `x64_dmem after (W64 (sp + 432))` THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM x64_seed] THEN MATCH_MP_TAC X64_SEED_UNTOUCHED THEN REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN CONJ_TAC THENL
           [REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC];
          MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 440` THEN CONJ_TAC THENL
           [REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
            MP_TAC (ASSUME `x64_wide_stack sp`) THEN REWRITE_TAC[x64_wide_stack]];
          DISJ1_TAC THEN REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
        SUBGOAL_THEN `x64_dmem after (W64 (sp + 432)) = x64_dmem first (W64 (sp + 432))` SUBST1_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN DISJ2_TAC THEN
          REWRITE_TAC[LE_ADD_LCANCEL; LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
          FIRST_ASSUM ACCEPT_TAC]];
      TRANS_TAC EQ_TRANS `x64_dmem after (W64 (sp + 433))` THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM x64_seed] THEN MATCH_MP_TAC X64_SEED_UNTOUCHED THEN REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 392` THEN CONJ_TAC THENL
           [REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC];
          MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 440` THEN CONJ_TAC THENL
           [REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
            MP_TAC (ASSUME `x64_wide_stack sp`) THEN REWRITE_TAC[x64_wide_stack]];
          DISJ1_TAC THEN REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
        SUBGOAL_THEN `x64_dmem after (W64 (sp + 433)) = x64_dmem first (W64 (sp + 433))` SUBST1_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN DISJ2_TAC THEN
          REWRITE_TAC[LE_ADD_LCANCEL; LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
          FIRST_ASSUM ACCEPT_TAC]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `x64_compare_n 7 (x64_dmem sent) (x64_regs sent RDI) (x64_regs sent RSI) = SOME XCmpGt`
    ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `x64_regs sent RDI = x64_boot_filename sp`;
                ASSUME `x64_regs sent RSI = W64 (3764 + bias)`] THEN
    MATCH_MP_TAC X64_BOOT_FILENAME_NOT_JOBS THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN TRY REFL_TAC THEN
  (* Stage 3: Compose with `strncmp` return -> 2-arg path -> `open@PLT`! *)
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(x64_low_reg stop RAX = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `x64_comparison_result sent stop` THEN REWRITE_TAC[x64_comparison_result] THEN
    DISCH_THEN (X_CHOOSE_THEN `cmp:x64_cmp` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN `cmp = XCmpGt` SUBST_ALL_TAC THENL
     [MP_TAC (TRANS (SYM (ASSUME `x64_compare_n 7 (x64_dmem sent) (x64_regs sent RDI) (x64_regs sent RSI) = SOME cmp`))
                (ASSUME `x64_compare_n 7 (x64_dmem sent) (x64_regs sent RDI) (x64_regs sent RSI) = SOME XCmpGt`)) THEN
      REWRITE_TAC[injectivity "option"];
      ASM_REWRITE_TAC[distinctness "x64_cmp"]];
    ALL_TAC] THEN
  MP_TAC (SPECL [`bias:num`; `sp:num`; `after:x64_data`; `x64_boot_filename sp`; `stop:x64_data`; `p:word64`]
    X64_MAIN_ROUTE_WITHOUT_OPTION) THEN
  REWRITE_TAC[ASSUME `x64_call_state (x64_compare_args bias (x64_argv_checked after) (x64_boot_filename sp)) (W64 (1498311 + bias)) = sent`;
              ASSUME `x64_call_sp after = W64 sp`;
              ASSUME `x64_option_at (x64_dmem sent) bias`;
              ASSUME `x64_path_at (x64_dmem sent) bias`;
              ASSUME `x64_compare_frame bias sent stop p`;
              ASSUME `~(x64_low_reg stop RAX = 0)`] THEN
  DISCH_THEN (fun h ->
    SUBGOAL_THEN `x64_low_reg after RDI = 2` (fun h2 ->
      MATCH_MP_TAC (SPEC `x64_boot_filename sp` (MP (CONJUNCT2 h) h2))) THENL
     [REWRITE_TAC[x64_low_reg; ASSUME `x64_regs after RDI = x64_regs first RDI`] THEN
      MP_TAC (ASSUME `x64_low_reg first RDI = 2`) THEN REWRITE_TAC[x64_low_reg];
      ALL_TAC]) THEN
  REWRITE_TAC[ASSUME `x64_regs after RSI = x64_regs first RSI`;
              ASSUME `x64_regs first RSI = W64 (sp + 400)`;
              X64_W64_OFFSET_W64] THEN
  SUBGOAL_THEN `(sp + 400) + 8 = sp + 408` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_numeric_main_boot_theorems =
 [ "X64_SEED_READ", X64_SEED_READ;
   "X64_ENSURE_READ", X64_ENSURE_READ;
   "X64_SEED_UNTOUCHED", X64_SEED_UNTOUCHED;
   "X64_SEED_LOCAL_DISJOINT", X64_SEED_LOCAL_DISJOINT;
   "X64_SEED_PRESERVES_OWNED", X64_SEED_PRESERVES_OWNED;
   "X64_SEED_RET_FRAME", X64_SEED_RET_FRAME;
   "X64_BOOT_PATHNAME", X64_BOOT_PATHNAME;
   "X64_BOOT_FILLED", X64_BOOT_FILLED;
   "X64_BOOT_OUTSIDE_STACK", X64_BOOT_OUTSIDE_STACK;
   "X64_BOOT_ARGUMENTS", X64_BOOT_ARGUMENTS;
   "X64_BOOT_FILENAME_NOT_JOBS", X64_BOOT_FILENAME_NOT_JOBS;
   "X64_BOOT_STACK_PRESERVES_BYTES_BELOW", X64_BOOT_STACK_PRESERVES_BYTES_BELOW;
   "X64_BOOT_MAIN_TO_OPEN_CAPSTONE", X64_BOOT_MAIN_TO_OPEN_CAPSTONE ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 numeric main boot theorem: " ^ name);
      Printf.printf "[X64 NUMERIC MAIN BOOT VERIFIED] %s\n%!" name)
    x64_numeric_main_boot_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_numeric_main_boot";;

