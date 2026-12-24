(* ========================================================================= *)
(* x64_elf_call.ml: Faithful HOL Light port of `X64ELFCall.v` and            *)
(* `AguaLProcessStatus.v` core exit-code classification over genuine         *)
(* fixed-width `word64`, `x64_state`, and `elf_install_image`.               *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel (`arith.ml` +   *)
(* `calc_num.ml`), zero extra axioms, zero cheats.                           *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open X64_compiler_bin;;
open Agua_arena_pool;;
open X64_elf_mapping;;

(* ------------------------------------------------------------------------- *)
(* Part 1: ELF64 PIE image installation with ABI region separation           *)
(* (`X64ELFCall.v`)                                                          *)
(* ------------------------------------------------------------------------- *)
let elf_separated = new_definition
 `elf_separated bias (abi_addr:word64->bool) <=>
    !p. abi_addr p ==> U64 p < bias \/ bias + 2642696 <= U64 p`;;

let elf_text_apart = new_definition
 `elf_text_apart tbase tlen (abi_addr:word64->bool) <=>
    !p. abi_addr p ==> U64 p < tbase \/ tbase + tlen <= U64 p`;;

let elf_mapped_data = new_definition
 `elf_mapped_data f bias slots value d =
    x64_set_mem d (elf_install_image f bias slots value (x64_dmem d))`;;

let ELF_MAPPED_REGS = prove
 (`!f bias slots value d. x64_regs (elf_mapped_data f bias slots value d) = x64_regs d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[elf_mapped_data; x64_set_mem; x64_regs]);;

let ELF_MAPPED_STAT = prove
 (`!f bias slots value d. x64_stat (elf_mapped_data f bias slots value d) = x64_stat d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[elf_mapped_data; x64_set_mem; x64_stat]);;

let ELF_INSTALLED_CALL = prove
 (`!f text bias slots value abi_addr d.
     elf_extent f = 2711704 /\
     elf_file_at f 1496380 text /\
     LENGTH text = 1132694 /\
     2642696 + bias < WORD64_MOD /\
     (!slot. MEM slot slots ==> slot + 8 <= 1500476 \/ 2633170 <= slot) /\
     (!slot. MEM slot slots ==> slot + 8 <= 2642696) /\
     elf_separated bias abi_addr ==>
     let orig = elf_mapped_data f bias slots value d in
     elf_bytes_at (x64_dmem orig) (W64 (1500476 + bias)) text /\
     elf_text_apart (1500476 + bias) (LENGTH text) abi_addr /\
     (!p. abi_addr p ==> x64_dmem orig p = x64_dmem d p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC let_CONV THEN REWRITE_TAC[elf_mapped_data; x64_set_mem; x64_dmem] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ELF_INSTALLED_TEXT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[elf_text_apart] THEN REPEAT STRIP_TAC THEN
    MP_TAC (REWRITE_RULE[elf_separated] (ASSUME `elf_separated bias abi_addr`)) THEN
    DISCH_THEN (MP_TAC o SPEC `p:word64`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [DISJ1_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `bias:num` THEN
      ASM_REWRITE_TAC[LE_ADDR];
      DISJ2_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `bias + 2642696` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(1500476 + bias) + 1132694 = bias + (1500476 + 1132694)` SUBST1_TAC THENL
       [SIMP_TAC[ADD_AC];
        REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV]];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ELF_INSTALLED_OUTSIDE THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC (REWRITE_RULE[elf_separated] (ASSUME `elf_separated bias abi_addr`)) THEN
    DISCH_THEN (MP_TAC o SPEC `p:word64`) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: ConAgua checker exit-code classification (`AguaLProcessStatus.v`) *)
(* Models print_verdict in ConAgua main.c (lines 79-95) over word64 RAX/RDX  *)
(* with exact pinned constants `checkerAccept = 0x414343455054` ("ACCEPT")   *)
(* and `checker_error_tag w = BAnd w 3` (`AguaLDriverErrorObservation.v`).   *)
(* ------------------------------------------------------------------------- *)
let CHECKER_ACCEPT = new_definition `CHECKER_ACCEPT = W64 71757147230292`;;

let checker_error_tag = new_definition
 `checker_error_tag w = eval_l_bin BAnd w (W64 3)`;;

let abort_status = new_definition
 `abort_status tag =
    if tag = W64 1 then 1
    else if tag = W64 2 then 2
    else 3`;;

let checker_exit_code = new_definition
 `checker_exit_code s =
    if x64_regs s RDX = W64 0 then
      if x64_regs s RAX = CHECKER_ACCEPT then 0 else 3
    else if x64_regs s RDX = W64 1 then 3
    else abort_status (checker_error_tag (x64_regs s RAX))`;;

let W64_0_NE_1 = prove
 (`~(W64 0 = W64 1)`,
  REWRITE_TAC[W64_EQ_IFF; U64_W64; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let W64_0_NE_2 = prove
 (`~(W64 0 = W64 2)`,
  REWRITE_TAC[W64_EQ_IFF; U64_W64; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let W64_1_NE_2 = prove
 (`~(W64 1 = W64 2)`,
  REWRITE_TAC[W64_EQ_IFF; U64_W64; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let CHECKER_ACCEPT_NE_1 = prove
 (`~(CHECKER_ACCEPT = W64 1)`,
  REWRITE_TAC[CHECKER_ACCEPT; W64_EQ_IFF; U64_W64; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let CHECKER_ERROR_TAG_UNSIGNED = prove
 (`!w. U64 (checker_error_tag w) = U64 w MOD 4`,
  GEN_TAC THEN REWRITE_TAC[checker_error_tag; eval_l_bin; w64_and; U64_W64] THEN
  SUBGOAL_THEN `3 MOD WORD64_MOD = 2 EXP 2 - 1` SUBST1_TAC THENL
   [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `64 = 2 + 62` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[BIT_OP_AND_MASK_MOD] THEN
  SUBGOAL_THEN `2 EXP 2 = 4` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `4` THEN CONJ_TAC THENL
   [MP_TAC (SPECL [`U64 w`; `4`] DIVISION) THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV]);;

let ABORT_STATUS_ZERO = prove
 (`abort_status (W64 0) = 3`,
  REWRITE_TAC[abort_status; W64_0_NE_1; W64_0_NE_2]);;

let ABORT_STATUS_ONE = prove
 (`abort_status (W64 1) = 1`,
  REWRITE_TAC[abort_status]);;

let ABORT_STATUS_TWO = prove
 (`abort_status (W64 2) = 2`,
  REWRITE_TAC[abort_status; GSYM W64_1_NE_2]);;

let EXIT_OK = prove
 (`!s. x64_regs s RDX = W64 0 ==>
       checker_exit_code s = if x64_regs s RAX = CHECKER_ACCEPT then 0 else 3`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[checker_exit_code]);;

let EXIT_ACCEPT = prove
 (`!s. x64_regs s RDX = W64 0 /\ x64_regs s RAX = CHECKER_ACCEPT ==>
       checker_exit_code s = 0`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[checker_exit_code]);;

let EXIT_RESOURCE = prove
 (`!s. x64_regs s RDX = W64 1 ==> checker_exit_code s = 3`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[checker_exit_code; GSYM W64_0_NE_1]);;

let EXIT_ABORT = prove
 (`!s. x64_regs s RDX = W64 2 ==>
       checker_exit_code s = abort_status (checker_error_tag (x64_regs s RAX))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[checker_exit_code; GSYM W64_0_NE_2; GSYM W64_1_NE_2]);;

let EXIT_ZERO_IFF = prove
 (`!s. checker_exit_code s = 0 <=>
       x64_regs s RDX = W64 0 /\ x64_regs s RAX = CHECKER_ACCEPT`,
  GEN_TAC THEN REWRITE_TAC[checker_exit_code] THEN
  ASM_CASES_TAC `x64_regs s RDX = W64 0` THEN ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    COND_CASES_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[abort_status] THEN
      REPEAT COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV]]);;

let x64_elf_call_theorems = [
  "ELF_MAPPED_REGS", ELF_MAPPED_REGS;
  "ELF_MAPPED_STAT", ELF_MAPPED_STAT;
  "ELF_INSTALLED_CALL", ELF_INSTALLED_CALL;
  "CHECKER_ACCEPT_NE_1", CHECKER_ACCEPT_NE_1;
  "CHECKER_ERROR_TAG_UNSIGNED", CHECKER_ERROR_TAG_UNSIGNED;
  "ABORT_STATUS_ZERO", ABORT_STATUS_ZERO;
  "ABORT_STATUS_ONE", ABORT_STATUS_ONE;
  "ABORT_STATUS_TWO", ABORT_STATUS_TWO;
  "EXIT_OK", EXIT_OK;
  "EXIT_ACCEPT", EXIT_ACCEPT;
  "EXIT_RESOURCE", EXIT_RESOURCE;
  "EXIT_ABORT", EXIT_ABORT;
  "EXIT_ZERO_IFF", EXIT_ZERO_IFF];;

let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Nonclosed x64_elf_call theorem: " ^ name);
    Printf.printf "[X64 ELF CALL VERIFIED] %s\n%!" name)
    x64_elf_call_theorems;;
