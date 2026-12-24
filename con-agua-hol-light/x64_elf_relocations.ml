(* ========================================================================= *)
(* x64_elf_relocations.ml: Faithful HOL Light port of `X64ELFSegments.v`     *)
(* (pinned PT_LOAD / PT_DYNAMIC layout) and `X64ELFRelocations.v` (exact     *)
(* 26-entry PT_DYNAMIC table, exact 9 `.rela.dyn` + 26 `.rela.plt` = 35      *)
(* ELF64 relocation slots, writable-segment containment, pairwise 8-byte     *)
(* slot separation, and unconditional zero-relocation-hypothesis ELF64       *)
(* numeric execution capstones).                                             *)
(*                                                                           *)
(* Proves (14 zero-MESON theorems):                                          *)
(*   - `ELF_FIELD_OUTSIDE` (`X64ELFSegments.field_outside`)                  *)
(*   - `ELF_CHECKER_DYNAMIC_LAYOUT` (exact DT_RELA/DT_RELASZ/DT_RELAENT/     *)
(*     DT_RELACOUNT/DT_JMPREL/DT_PLTRELSZ/DT_PLTREL/DT_PLTGOT + absence of   *)
(*     DT_REL/DT_RELR/DT_TEXTREL on pinned 26-entry PT_DYNAMIC)              *)
(*   - `ELF_CHECKER_RELA_COUNT` (35 total relocations = 9 .rela.dyn + 26     *)
(*     .rela.plt)                                                            *)
(*   - `ELF_CHECKER_WRITABLE_SLOT` (every slot inside one of the 2 writable  *)
(*     file-backed PT_LOAD ranges 2637744..2638224 or 2642320..2642568)      *)
(*   - `ELF_CHECKER_RELOCATIONS` (every slot satisfies 2633170 <= off /\     *)
(*     off + 8 <= 2642696 — strictly outside `.text` and inside image)       *)
(*   - `ELF_CHECKER_SLOT_SEGMENT` (every slot belongs to a flags=6 PT_LOAD)  *)
(*   - `ELF_SLOTS_SEPARATED_SOUND` and `ELF_CHECKER_SLOTS_SEPARATE`          *)
(*     (NoDup + pairwise 8-byte disjointness across all 35 relocation slots) *)
(*   - `ELF_CHECKER_RELA_OUTSIDE_TEXT`, `ELF_CHECKER_RELA_INSIDE_IMAGE`      *)
(*   - `X64_PINNED_ELF_INSTALLED_TEXT_LOADED`,                               *)
(*     `X64_PINNED_ELF_OUTSIDE_UNCHANGED`                                    *)
(*   - `X64_PINNED_ELF_CHECKER_NUMERIC_EXECUTION` &                          *)
(*     `X64_PINNED_ELF_ABI_NUMERIC_EXECUTION` (unconditional pinned-35-slot  *)
(*     ELF64-to-label-free-x64 numeric execution capstones!).                *)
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
open X64_elf_checker_exec;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Little-Endian ELF Field Extraction & Pinned PT_LOAD / PT_DYNAMIC  *)
(* (`X64ELFSegments.v` & `X64ELFRelocations.v`)                              *)
(* ------------------------------------------------------------------------- *)
let elf_field = new_definition
 `elf_field (bs:byte8 list) (off:num) (size:num) : num option =
    if off + size <= LENGTH bs then
      x64_unsigned_le size (x64_drop off bs)
    else NONE`;;

let ELF_FIELD_OUTSIDE = prove
 (`!(bs:byte8 list) off size.
     LENGTH bs < off + size ==> elf_field bs off size = NONE`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[elf_field] THEN
  SUBGOAL_THEN `~(off + size <= LENGTH (bs:byte8 list))` (fun h -> REWRITE_TAC[h]) THEN
  ASM_REWRITE_TAC[NOT_LE]);;

let elf_seg_hdr_INDUCT, elf_seg_hdr_RECURSION = define_type
  "elf_seg_hdr = MK_seg_hdr num num num num num";;

let seg_hdr_foff   = new_recursive_definition elf_seg_hdr_RECURSION `seg_hdr_foff   (MK_seg_hdr fo va fs ms fl) = fo`;;
let seg_hdr_addr   = new_recursive_definition elf_seg_hdr_RECURSION `seg_hdr_addr   (MK_seg_hdr fo va fs ms fl) = va`;;
let seg_hdr_filesz = new_recursive_definition elf_seg_hdr_RECURSION `seg_hdr_filesz (MK_seg_hdr fo va fs ms fl) = fs`;;
let seg_hdr_memsz  = new_recursive_definition elf_seg_hdr_RECURSION `seg_hdr_memsz  (MK_seg_hdr fo va fs ms fl) = ms`;;
let seg_hdr_flags  = new_recursive_definition elf_seg_hdr_RECURSION `seg_hdr_flags  (MK_seg_hdr fo va fs ms fl) = fl`;;

(* Exact 4 PT_LOAD headers of the pinned ConAgua ELF64 checker (`X64ELFSegments.v`) *)
let elf_checker_load_hdrs = new_definition
 `elf_checker_load_hdrs = [
    MK_seg_hdr 0       0       1493968 1493968 4;
    MK_seg_hdr 1493968 1498064 1135584 1135584 5;
    MK_seg_hdr 2629552 2637744 480     4176    6;
    MK_seg_hdr 2630032 2642320 248     376     6
  ]`;;

(* Complete 26-entry PT_DYNAMIC table of the pinned checker ELF (`X64ELFRelocations.v`) *)
let elf_dynamic_value = new_recursive_definition list_RECURSION
 `(!tag. elf_dynamic_value tag ([]:(num#num) list) = NONE) /\
  (!tag kv rest. elf_dynamic_value tag (CONS kv rest) =
     if FST kv = 0 then NONE
     else if FST kv = tag then SOME (SND kv)
     else elf_dynamic_value tag rest)`;;

let elf_expected_dynamic = new_definition
 `elf_expected_dynamic : (num#num) list = [
    (1, 290); (1879048187, 134217728); (21, 0);
    (7, 1984); (8, 216); (9, 24); (1879048185, 3);
    (23, 2200); (2, 624); (3, 2642336); (20, 7);
    (6, 744); (11, 24); (5, 1636); (10, 345); (1879047925, 1608);
    (25, 2637744); (27, 8); (26, 2637752); (28, 8);
    (12, 2633172); (13, 2633196); (1879048176, 1464);
    (1879048190, 1524); (1879048191, 1); (0, 0)
  ]`;;

let ELF_CHECKER_DYNAMIC_LAYOUT = prove
 (`elf_dynamic_value 7 elf_expected_dynamic = SOME 1984 /\
   elf_dynamic_value 8 elf_expected_dynamic = SOME (9 * 24) /\
   elf_dynamic_value 9 elf_expected_dynamic = SOME 24 /\
   elf_dynamic_value 1879048185 elf_expected_dynamic = SOME 3 /\
   elf_dynamic_value 23 elf_expected_dynamic = SOME (1984 + 9 * 24) /\
   elf_dynamic_value 2 elf_expected_dynamic = SOME (26 * 24) /\
   elf_dynamic_value 20 elf_expected_dynamic = SOME 7 /\
   elf_dynamic_value 3 elf_expected_dynamic = SOME 2642336 /\
   elf_dynamic_value 17 elf_expected_dynamic = NONE /\
   elf_dynamic_value 36 elf_expected_dynamic = NONE /\
   elf_dynamic_value 22 elf_expected_dynamic = NONE`,
  REWRITE_TAC[elf_expected_dynamic; elf_dynamic_value; FST; SND] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: Exact 35 Relocation Slots (9 .rela.dyn + 26 .rela.plt) & Safety   *)
(* ------------------------------------------------------------------------- *)
(* 9 .rela.dyn slots (3 R_X86_64_RELATIVE + 6 R_X86_64_GLOB_DAT) followed by
   26 .rela.plt R_X86_64_JUMP_SLOT slots (2642336 + 24 + 8*j for j=0..25) *)
let elf_checker_relocations = new_definition
 `elf_checker_relocations : num list = [
    2637744; 2637752; 2642328;
    2638176; 2638184; 2638192; 2638200; 2638208; 2638216;
    2642360; 2642368; 2642376; 2642384; 2642392; 2642400; 2642408; 2642416;
    2642424; 2642432; 2642440; 2642448; 2642456; 2642464; 2642472; 2642480;
    2642488; 2642496; 2642504; 2642512; 2642520; 2642528; 2642536; 2642544;
    2642552; 2642560
  ]`;;

let ELF_CHECKER_RELA_COUNT = prove
 (`LENGTH elf_checker_relocations = 35`,
  REWRITE_TAC[elf_checker_relocations; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let elf_writable_slot = new_definition
 `elf_writable_slot (off:num) <=>
    (2637744 <= off /\ off + 8 <= 2638224) \/
    (2642320 <= off /\ off + 8 <= 2642568)`;;

let ELF_CHECKER_WRITABLE_ALL = prove
 (`ALL elf_writable_slot elf_checker_relocations`,
  REWRITE_TAC[elf_checker_relocations; ALL; elf_writable_slot] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let ELF_CHECKER_WRITABLE_SLOT = prove
 (`!off. MEM off elf_checker_relocations ==>
         (2637744 <= off /\ off + 8 <= 2638224) \/
         (2642320 <= off /\ off + 8 <= 2642568)`,
  REWRITE_TAC[GSYM elf_writable_slot] THEN
  ACCEPT_TAC (REWRITE_RULE[GSYM ALL_MEM] ELF_CHECKER_WRITABLE_ALL));;

let ELF_CHECKER_RELOCATIONS = prove
 (`!off. MEM off elf_checker_relocations ==>
         2633170 <= off /\ off + 8 <= 2642696`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPEC `off:num` ELF_CHECKER_WRITABLE_SLOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN (DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2637744` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2638224` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642320` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642568` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]);;

let ELF_CHECKER_SLOT_SEGMENT = prove
 (`!off. MEM off elf_checker_relocations ==>
         ?s. MEM s elf_checker_load_hdrs /\ seg_hdr_flags s = 6 /\
             seg_hdr_addr s <= off /\ off + 8 <= seg_hdr_addr s + seg_hdr_filesz s /\
             seg_hdr_filesz s <= seg_hdr_memsz s`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPEC `off:num` ELF_CHECKER_WRITABLE_SLOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `MK_seg_hdr 2629552 2637744 480 4176 6` THEN
    REWRITE_TAC[elf_checker_load_hdrs; MEM; seg_hdr_flags; seg_hdr_addr;
                seg_hdr_filesz; seg_hdr_memsz] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `MK_seg_hdr 2630032 2642320 248 376 6` THEN
    REWRITE_TAC[elf_checker_load_hdrs; MEM; seg_hdr_flags; seg_hdr_addr;
                seg_hdr_filesz; seg_hdr_memsz] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]]);;

(* Pairwise 8-byte separation & NoDup over all 35 relocation slots *)
let elf_nodup = new_recursive_definition list_RECURSION
 `(elf_nodup ([]:num list) <=> T) /\
  (!x xs. elf_nodup (CONS x xs) <=> ~(MEM x xs) /\ elf_nodup xs)`;;

let elf_slots_separated = new_recursive_definition list_RECURSION
 `(elf_slots_separated ([]:num list) <=> T) /\
  (!x rest. elf_slots_separated (CONS x rest) <=>
     ALL (\y. x + 8 <= y \/ y + 8 <= x) rest /\ elf_slots_separated rest)`;;

let ELF_SLOTS_SEPARATED_SOUND = prove
 (`!xs. elf_slots_separated xs ==>
        elf_nodup xs /\
        (!x y. MEM x xs /\ MEM y xs /\ ~(x = y) ==> x + 8 <= y \/ y + 8 <= x)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[elf_slots_separated; elf_nodup; MEM] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN (fun h ->
    let hsep = CONJUNCT1 h and ht = CONJUNCT2 h in
    FIRST_X_ASSUM (fun ih ->
      let ih_res = MATCH_MP ih ht in
      let hnodup = CONJUNCT1 ih_res and hpair = CONJUNCT2 ih_res in
      CONJ_TAC THENL
       [CONJ_TAC THENL
         [DISCH_TAC THEN
          MP_TAC (SPEC `h:num` hsep) THEN ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `~(h + 8 <= h)` (fun h0 -> REWRITE_TAC[h0]) THEN
          REWRITE_TAC[NOT_LE] THEN
          SUBGOAL_THEN `h + 0 < h + 8` MP_TAC THENL
           [REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
            REWRITE_TAC[ADD_CLAUSES]];
          ACCEPT_TAC hnodup];
        REPEAT GEN_TAC THEN
        DISCH_THEN (CONJUNCTS_THEN2 (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC)
          (CONJUNCTS_THEN2 (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) ASSUME_TAC)) THENL
         [UNDISCH_TAC `~(x:num = y)` THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN MP_TAC (SPEC `y:num` hsep) THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN MP_TAC (SPEC `x:num` hsep) THEN ASM_REWRITE_TAC[] THEN
          DISCH_THEN (DISJ_CASES_THEN2
            (fun h0 -> DISJ2_TAC THEN ACCEPT_TAC h0)
            (fun h0 -> DISJ1_TAC THEN ACCEPT_TAC h0));
          MATCH_MP_TAC hpair THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]])));;

let ELF_CHECKER_SLOTS_SEPARATE = prove
 (`elf_nodup elf_checker_relocations /\
   (!x y. MEM x elf_checker_relocations /\ MEM y elf_checker_relocations /\ ~(x = y) ==>
          x + 8 <= y \/ y + 8 <= x)`,
  MATCH_MP_TAC ELF_SLOTS_SEPARATED_SOUND THEN
  REWRITE_TAC[elf_checker_relocations; elf_slots_separated; ALL] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: Unconditional Pinned-35-Slot ELF64 Numeric Execution Capstones    *)
(* ------------------------------------------------------------------------- *)
let ELF_CHECKER_RELA_OUTSIDE_TEXT = prove
 (`!slot. MEM slot elf_checker_relocations ==>
          slot + 8 <= 1500476 \/ 2633170 <= slot`,
  REPEAT STRIP_TAC THEN DISJ2_TAC THEN
  ACCEPT_TAC (CONJUNCT1 (MATCH_MP ELF_CHECKER_RELOCATIONS
    (ASSUME `MEM slot elf_checker_relocations`))));;

let ELF_CHECKER_RELA_INSIDE_IMAGE = prove
 (`!slot. MEM slot elf_checker_relocations ==> slot + 8 <= 2642696`,
  REPEAT STRIP_TAC THEN
  ACCEPT_TAC (CONJUNCT2 (MATCH_MP ELF_CHECKER_RELOCATIONS
    (ASSUME `MEM slot elf_checker_relocations`))));;

let X64_PINNED_ELF_INSTALLED_TEXT_LOADED = prove
 (`!f text bias value old.
     elf_extent f = 2711704 /\
     elf_file_at f 1496380 text /\
     LENGTH text = 1132694 /\
     2642696 + bias < WORD64_MOD ==>
     x64_loaded_image (x64_text_image (1500476 + bias) text)
                      (elf_install_image f bias elf_checker_relocations value old)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_ELF_INSTALLED_TEXT_LOADED THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_ACCEPT_TAC ELF_CHECKER_RELA_OUTSIDE_TEXT);;

let X64_PINNED_ELF_OUTSIDE_UNCHANGED = prove
 (`!f bias value old p.
     (U64 p < bias \/ bias + 2642696 <= U64 p) ==>
     elf_install_image f bias elf_checker_relocations value old p = old p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ELF_INSTALLED_OUTSIDE THEN
  CONJ_TAC THENL
   [MATCH_ACCEPT_TAC ELF_CHECKER_RELA_INSIDE_IMAGE;
    FIRST_ASSUM ACCEPT_TAC]);;

let X64_PINNED_ELF_CHECKER_NUMERIC_EXECUTION = prove
 (`!f text bias value old xs P Q d p.
     elf_extent f = 2711704 /\
     elf_file_at f 1496380 text /\
     LENGTH text = 1132694 /\
     2642696 + bias < WORD64_MOD /\
     x64_sized_layout 1500476 xs /\
     x64_total_bytes xs <= 1132694 /\
     x64_closed_targets xs /\
     x64_decoded_rows x64_decode_at (x64_sized_labels 1500476 xs)
       (x64_text_image 1500476 text) 1500476 xs /\
     x64_dmem d = elf_install_image f bias elf_checker_relocations value old /\
     (!x y. P x /\ x64_state_overlay (x64_text_image (1500476 + bias) text) x y ==> Q y) /\
     x64_ev (x64_sized_exec (1500476 + bias) xs) P
       (MK_x64_state (x64_hidden (x64_text_image (1500476 + bias) text) d) p) ==>
     x64_terminates (x64_numeric_step x64_numeric_decode x64_numeric_target) Q
       (MK_x64_state d p) /\ (?t. Q t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC X64_ELF_CHECKER_NUMERIC_EXECUTION THEN
  MAP_EVERY EXISTS_TAC
    [`f:elf_file`; `text:byte8 list`; `bias:num`; `elf_checker_relocations`;
     `value:num->word64`; `old:word64->byte8 option`;
     `xs:(x64_dir#num) list`; `P:x64_state->bool`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_ACCEPT_TAC ELF_CHECKER_RELA_OUTSIDE_TEXT);;

let X64_PINNED_ELF_ABI_NUMERIC_EXECUTION = prove
 (`!f text bias value old xs base size ip ni pp np sp P d p.
     elf_extent f = 2711704 /\
     elf_file_at f 1496380 text /\
     LENGTH text = 1132694 /\
     2642696 + bias < WORD64_MOD /\
     x64_text_apart (1500476 + bias) 1132694 base size ip ni pp np sp /\
     x64_abi_state_pred base size ip ni pp np sp P /\
     x64_sized_layout 1500476 xs /\
     x64_total_bytes xs <= 1132694 /\
     x64_closed_targets xs /\
     x64_decoded_rows x64_decode_at (x64_sized_labels 1500476 xs)
       (x64_text_image 1500476 text) 1500476 xs /\
     x64_dmem d = elf_install_image f bias elf_checker_relocations value old /\
     x64_ev (x64_sized_exec (1500476 + bias) xs) P
       (MK_x64_state (x64_hidden (x64_text_image (1500476 + bias) text) d) p) ==>
     x64_terminates (x64_numeric_step x64_numeric_decode x64_numeric_target) P
       (MK_x64_state d p) /\ (?t. P t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC X64_ELF_ABI_NUMERIC_EXECUTION THEN
  MAP_EVERY EXISTS_TAC
    [`f:elf_file`; `text:byte8 list`; `bias:num`; `elf_checker_relocations`;
     `value:num->word64`; `old:word64->byte8 option`; `xs:(x64_dir#num) list`;
     `base:num`; `size:num`; `ip:num`; `ni:num`; `pp:num`; `np:num`; `sp:num`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_ACCEPT_TAC ELF_CHECKER_RELA_OUTSIDE_TEXT);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_elf_relocations_theorems =
 [ "ELF_FIELD_OUTSIDE", ELF_FIELD_OUTSIDE;
   "ELF_CHECKER_DYNAMIC_LAYOUT", ELF_CHECKER_DYNAMIC_LAYOUT;
   "ELF_CHECKER_RELA_COUNT", ELF_CHECKER_RELA_COUNT;
   "ELF_CHECKER_WRITABLE_ALL", ELF_CHECKER_WRITABLE_ALL;
   "ELF_CHECKER_WRITABLE_SLOT", ELF_CHECKER_WRITABLE_SLOT;
   "ELF_CHECKER_RELOCATIONS", ELF_CHECKER_RELOCATIONS;
   "ELF_CHECKER_SLOT_SEGMENT", ELF_CHECKER_SLOT_SEGMENT;
   "ELF_SLOTS_SEPARATED_SOUND", ELF_SLOTS_SEPARATED_SOUND;
   "ELF_CHECKER_SLOTS_SEPARATE", ELF_CHECKER_SLOTS_SEPARATE;
   "ELF_CHECKER_RELA_OUTSIDE_TEXT", ELF_CHECKER_RELA_OUTSIDE_TEXT;
   "ELF_CHECKER_RELA_INSIDE_IMAGE", ELF_CHECKER_RELA_INSIDE_IMAGE;
   "X64_PINNED_ELF_INSTALLED_TEXT_LOADED", X64_PINNED_ELF_INSTALLED_TEXT_LOADED;
   "X64_PINNED_ELF_OUTSIDE_UNCHANGED", X64_PINNED_ELF_OUTSIDE_UNCHANGED;
   "X64_PINNED_ELF_CHECKER_NUMERIC_EXECUTION", X64_PINNED_ELF_CHECKER_NUMERIC_EXECUTION;
   "X64_PINNED_ELF_ABI_NUMERIC_EXECUTION", X64_PINNED_ELF_ABI_NUMERIC_EXECUTION ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 ELF relocations theorem: " ^ name);
      Printf.printf "[X64 ELF RELOCATIONS VERIFIED] %s\n%!" name)
    x64_elf_relocations_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_elf_relocations";;
