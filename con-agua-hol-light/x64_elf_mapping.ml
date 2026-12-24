(* ========================================================================= *)
(* x64_elf_mapping.ml: Faithful HOL Light port of `X64ELFMapping.v`          *)
(* (byte-level ELF64 PIE segment loader and relocation overlay over genuine  *)
(* fixed-width `word64` / `byte8` and `x64_semantics.ml`).                   *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel (`arith.ml` +   *)
(* `calc_num.ml`), zero extra axioms, zero cheats.                           *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;

let elf_file_INDUCT, elf_file_RECURSION = define_type
  "elf_file = MK_elf_file num (num->byte8)";;

let elf_extent = new_recursive_definition elf_file_RECURSION `elf_extent (MK_elf_file ext oct) = ext`;;
let elf_octet  = new_recursive_definition elf_file_RECURSION `elf_octet  (MK_elf_file ext oct) = oct`;;

let elf_segment_INDUCT, elf_segment_RECURSION = define_type
  "elf_segment = MK_elf_seg num num num num";;

let seg_vaddr  = new_recursive_definition elf_segment_RECURSION `seg_vaddr  (MK_elf_seg va fo ms fs) = va`;;
let seg_foff   = new_recursive_definition elf_segment_RECURSION `seg_foff   (MK_elf_seg va fo ms fs) = fo`;;
let seg_memsz  = new_recursive_definition elf_segment_RECURSION `seg_memsz  (MK_elf_seg va fo ms fs) = ms`;;
let seg_filesz = new_recursive_definition elf_segment_RECURSION `seg_filesz (MK_elf_seg va fo ms fs) = fs`;;

let elf_nth = new_recursive_definition list_RECURSION
 `(!i. elf_nth [] i = NONE) /\
  (!x xs i. elf_nth (CONS x xs) i = if i = 0 then SOME x else elf_nth xs (i - 1))`;;

let elf_file_at = new_definition
 `elf_file_at f pos xs <=>
    pos + LENGTH xs <= elf_extent f /\
    !i x. elf_nth xs i = SOME x ==> elf_octet f (pos + i) = x`;;

let elf_region = new_recursive_definition num_RECURSION
 `(!f pos. elf_region f pos 0 = []) /\
  (!f pos n. elf_region f pos (SUC n) = CONS (elf_octet f pos) (elf_region f (pos + 1) n))`;;

let ELF_REGION_EXACT = prove
 (`!xs f pos. elf_file_at f pos xs ==> elf_region f pos (LENGTH xs) = xs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH; elf_region; elf_file_at] THEN
  STRIP_TAC THEN REWRITE_TAC[CONS_11] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM (MP_TAC o SPECL [`0`; `h:byte8`]) THEN
    REWRITE_TAC[elf_nth; ADD_CLAUSES] THEN DISCH_THEN ACCEPT_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[elf_file_at] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(pos + 1) + LENGTH (t:byte8 list) = pos + SUC (LENGTH (t:byte8 list))` SUBST1_TAC THENL
       [REWRITE_TAC[ONE; ADD_CLAUSES]; ASM_REWRITE_TAC[]];
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPECL [`SUC i`; `x:byte8`]) THEN
      REWRITE_TAC[elf_nth; NOT_SUC; SUC_SUB1] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `pos + SUC i = (pos + 1) + i` SUBST1_TAC THENL
       [REWRITE_TAC[ONE; ADD_CLAUSES]; DISCH_THEN ACCEPT_TAC]]]);;

let elf_inside = new_definition
 `elf_inside va lo len <=> lo <= va /\ va < lo + len`;;

let elf_map_byte = new_recursive_definition list_RECURSION
 `(!f va old. elf_map_byte [] f va old = old) /\
  (!s tail f va old. elf_map_byte (CONS s tail) f va old =
     if elf_inside va (seg_vaddr s) (seg_memsz s) then
       let delta = va - seg_vaddr s in
       if delta < seg_filesz s then SOME (elf_octet f (seg_foff s + delta))
       else SOME (B8 0)
     else elf_map_byte tail f va old)`;;

let elf_relocate = new_recursive_definition list_RECURSION
 `(!value va old. elf_relocate [] value va old = old) /\
  (!slot tail value va old. elf_relocate (CONS slot tail) value va old =
     let now =
       if elf_inside va slot 8 then
         SOME (B8 (U64 (value slot) DIV (2 EXP (8 * (va - slot)))))
       else old in
     elf_relocate tail value va now)`;;

let ELF_RELOCATE_OUTSIDE = prove
 (`!slots value va old.
     (!slot. MEM slot slots ==> va < slot \/ slot + 8 <= va) ==>
     elf_relocate slots value va old = old`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[elf_relocate; MEM] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~elf_inside va h 8` ASSUME_TAC THENL
   [REWRITE_TAC[elf_inside; DE_MORGAN_THM; NOT_LE; NOT_LT] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN CONV_TAC (LAND_CONV let_CONV) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

(* Exact 4 PT_LOAD segments of the pinned ConAgua checker ELF (`X64ELFSegments.v`) *)
let elf_checker_loads = new_definition
 `elf_checker_loads = [
    MK_elf_seg 0       0       1493968 1493968;
    MK_elf_seg 1498064 1493968 1135584 1135584;
    MK_elf_seg 2637744 2629552 4176    4176;
    MK_elf_seg 2642320 2630032 376     376
  ]`;;

let ELF_TEXT_MAPPING = prove
 (`!f va old.
     1500476 <= va /\ va < 2633170 ==>
     elf_map_byte elf_checker_loads f va old = SOME (elf_octet f (va - 4096))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[elf_checker_loads; elf_map_byte; elf_inside; seg_vaddr; seg_foff; seg_memsz; seg_filesz] THEN
  SUBGOAL_THEN `~(0 <= va /\ va < 0 + 1493968)` (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[DE_MORGAN_THM; NOT_LT] THEN DISJ2_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `1500476` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `1498064 <= va /\ va < 1498064 + 1135584` (fun h -> REWRITE_TAC[h]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `1500476` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2633170` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  CONV_TAC (LAND_CONV let_CONV) THEN
  MP_TAC (REWRITE_RULE[LE_EXISTS] (ASSUME `1500476 <= va`)) THEN
  DISCH_THEN (X_CHOOSE_THEN `d:num` (fun hd ->
    SUBGOAL_THEN `va - 1498064 = 2412 + d` ASSUME_TAC THENL
     [REWRITE_TAC[hd] THEN
      SUBGOAL_THEN `1500476 + d = 1498064 + (2412 + d)` SUBST1_TAC THENL
       [REWRITE_TAC[ADD_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[ADD_SUB2]];
      ALL_TAC] THEN
    SUBGOAL_THEN `va - 4096 = 1496380 + d` ASSUME_TAC THENL
     [REWRITE_TAC[hd] THEN
      SUBGOAL_THEN `1500476 + d = 4096 + (1496380 + d)` SUBST1_TAC THENL
       [REWRITE_TAC[ADD_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[ADD_SUB2]];
      ALL_TAC] THEN
    SUBGOAL_THEN `d < 1132694` ASSUME_TAC THENL
     [MP_TAC (REWRITE_RULE[hd] (ASSUME `va < 2633170`)) THEN
      SUBGOAL_THEN `2633170 = 1500476 + 1132694` SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[LT_ADD_LCANCEL] THEN DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `2412 + d < 1135584` (fun hlt -> ASM_REWRITE_TAC[hlt]) THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2412 + 1132694` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
      AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[ADD_ASSOC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV])));;

let ELF_UNMAPPED = prove
 (`!f va old.
     2642696 <= va ==>
     elf_map_byte elf_checker_loads f va old = old`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[elf_checker_loads; elf_map_byte; elf_inside; seg_vaddr; seg_memsz] THEN
  SUBGOAL_THEN `~(0 <= va /\ va < 0 + 1493968)` (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[DE_MORGAN_THM; NOT_LT] THEN DISJ2_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `~(1498064 <= va /\ va < 1498064 + 1135584)` (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[DE_MORGAN_THM; NOT_LT] THEN DISJ2_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `~(2637744 <= va /\ va < 2637744 + 4176)` (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[DE_MORGAN_THM; NOT_LT] THEN DISJ2_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `~(2642320 <= va /\ va < 2642320 + 376)` (fun h -> REWRITE_TAC[h]) THEN
  REWRITE_TAC[DE_MORGAN_THM; NOT_LT] THEN DISJ2_TAC THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let elf_bytes_at = new_definition
 `elf_bytes_at (m:word64->byte8 option) (base:word64) (xs:byte8 list) <=>
    !i x. elf_nth xs i = SOME x ==> m (w64_offset base i) = SOME x`;;

let elf_install_image = new_definition
 `elf_install_image f bias slots value (old:word64->byte8 option) (p:word64) =
    if U64 p < bias then old p
    else
      let va = U64 p - bias in
      elf_relocate slots value va (elf_map_byte elf_checker_loads f va (old p))`;;

let ELF_NTH_LT = prove
 (`!xs i x. elf_nth xs i = SOME x ==> i < LENGTH xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[elf_nth; distinctness "option"; LENGTH] THEN
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `k:num` SUBST1_TAC) (SPEC `i:num` num_CASES) THENL
   [REWRITE_TAC[LT_0];
    REWRITE_TAC[NOT_SUC; SUC_SUB1; LT_SUC] THEN FIRST_X_ASSUM MATCH_ACCEPT_TAC]);;

let ELF_INSTALLED_TEXT = prove
 (`!f text bias slots value old.
     elf_extent f = 2711704 /\
     elf_file_at f 1496380 text /\
     LENGTH text = 1132694 /\
     2642696 + bias < WORD64_MOD /\
     (!slot. MEM slot slots ==> slot + 8 <= 1500476 \/ 2633170 <= slot) ==>
     elf_bytes_at (elf_install_image f bias slots value old) (W64 (1500476 + bias)) text`,
  REPEAT GEN_TAC THEN REWRITE_TAC[elf_bytes_at; elf_file_at] THEN
  STRIP_TAC THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `i < 1132694` ASSUME_TAC THENL
   [ASM_MESON_TAC[ELF_NTH_LT]; ALL_TAC] THEN
  REWRITE_TAC[elf_install_image; w64_offset; U64_W64] THEN
  SUBGOAL_THEN `(1500476 + bias) < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `2642696 + bias` THEN
    ASM_REWRITE_TAC[LE_ADD_RCANCEL] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1500476 + bias) + i < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2642696 + bias` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(1500476 + bias) + i = (1500476 + i) + bias` SUBST1_TAC THENL
     [SIMP_TAC[ADD_AC]; REWRITE_TAC[LT_ADD_RCANCEL]] THEN
    MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `1500476 + 1132694` THEN
    ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  SUBGOAL_THEN `~((1500476 + bias) + i < bias)` (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[NOT_LT] THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `1500476 + bias` THEN
    REWRITE_TAC[LE_ADD; LE_ADDR]; ALL_TAC] THEN
  CONV_TAC (LAND_CONV let_CONV) THEN
  SUBGOAL_THEN `((1500476 + bias) + i) - bias = 1500476 + i` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1500476 + bias) + i = bias + (1500476 + i)` SUBST1_TAC THENL
     [SIMP_TAC[ADD_AC]; REWRITE_TAC[ADD_SUB2]];
    ALL_TAC] THEN
  SUBGOAL_THEN `1500476 <= 1500476 + i /\ 1500476 + i < 2633170` ASSUME_TAC THENL
   [REWRITE_TAC[LE_ADD] THEN
    SUBGOAL_THEN `2633170 = 1500476 + 1132694` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `elf_relocate slots value (1500476 + i) (elf_map_byte elf_checker_loads f (1500476 + i) (old (W64 ((1500476 + bias) + i)))) =
                elf_map_byte elf_checker_loads f (1500476 + i) (old (W64 ((1500476 + bias) + i)))`
    (fun h -> REWRITE_TAC[h]) THENL
   [MATCH_MP_TAC ELF_RELOCATE_OUTSIDE THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `slot:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [DISJ2_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `1500476` THEN ASM_REWRITE_TAC[LE_ADD];
      DISJ1_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2633170` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ELF_TEXT_MAPPING] THEN
  SUBGOAL_THEN `(1500476 + i) - 4096 = 1496380 + i` SUBST1_TAC THENL
   [SUBGOAL_THEN `1500476 + i = 4096 + (1496380 + i)` SUBST1_TAC THENL
     [REWRITE_TAC[ADD_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[ADD_SUB2]];
    AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let ELF_INSTALLED_OUTSIDE = prove
 (`!f bias slots value old p.
     (!slot. MEM slot slots ==> slot + 8 <= 2642696) /\
     (U64 p < bias \/ bias + 2642696 <= U64 p) ==>
     elf_install_image f bias slots value old p = old p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[elf_install_image] THENL
   [ASM_REWRITE_TAC[];
    MP_TAC (REWRITE_RULE[LE_EXISTS] (ASSUME `bias + 2642696 <= U64 p`)) THEN
    DISCH_THEN (X_CHOOSE_THEN `d:num` (fun hd ->
      SUBGOAL_THEN `~(U64 p < bias)` (fun hlt -> REWRITE_TAC[hlt]) THENL
       [REWRITE_TAC[NOT_LT; hd; GSYM ADD_ASSOC; LE_ADD]; ALL_TAC] THEN
      CONV_TAC (LAND_CONV let_CONV) THEN
      SUBGOAL_THEN `U64 p - bias = 2642696 + d` SUBST1_TAC THENL
       [REWRITE_TAC[hd; GSYM ADD_ASSOC; ADD_SUB2]; ALL_TAC] THEN
      SUBGOAL_THEN `2642696 <= 2642696 + d` ASSUME_TAC THENL [REWRITE_TAC[LE_ADD]; ALL_TAC] THEN
      ASM_SIMP_TAC[ELF_UNMAPPED] THEN MATCH_MP_TAC ELF_RELOCATE_OUTSIDE THEN
      REPEAT STRIP_TAC THEN DISJ2_TAC THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696` THEN
      ASM_SIMP_TAC[LE_ADD]))]);;

let x64_elf_mapping_theorems = [
  "ELF_REGION_EXACT", ELF_REGION_EXACT;
  "ELF_RELOCATE_OUTSIDE", ELF_RELOCATE_OUTSIDE;
  "ELF_TEXT_MAPPING", ELF_TEXT_MAPPING;
  "ELF_UNMAPPED", ELF_UNMAPPED;
  "ELF_INSTALLED_TEXT", ELF_INSTALLED_TEXT;
  "ELF_INSTALLED_OUTSIDE", ELF_INSTALLED_OUTSIDE];;

let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Nonclosed x64_elf_mapping theorem: " ^ name);
    Printf.printf "[X64 ELF MAPPING VERIFIED] %s\n%!" name)
    x64_elf_mapping_theorems;;
