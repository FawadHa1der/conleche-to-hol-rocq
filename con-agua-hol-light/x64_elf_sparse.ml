(* ========================================================================= *)
(* x64_elf_sparse.ml: Faithful HOL Light port of:                            *)
(*   1. `X64ELFContent.v`: byte-slice overlay `elf_put_slice`, readback      *)
(*      (`ELF_PUT_HIT`, `ELF_PUT_BEFORE`, `ELF_PUT_AFTER`, `ELF_PUT_UNCHANGED`), *)
(*      pinned checker ELF file predicate `elf_checker_file` (extent 2711704, *)
(*      header 0..680, relas 1984..2824, text 1496380..2629074, dynamic      *)
(*      2629568..2629984), `elf_checker_file_bytes`, `ELF_CHECKER_SLICES`,   *)
(*      `ELF_CHECKER_BYTES_UNCHANGED`, and `ELF_CHECKER_OUTSIDE`.            *)
(*   2. `X64ELFSparse.v`: finite sparse file overlays `elf_present`,         *)
(*      `elf_room` (exact complement of header, relas, pins, text, dynamic), *)
(*      `elf_check_from`, `elf_overlay`, `elf_rebuild`, `ELF_OVERLAY_HIT`,   *)
(*      `ELF_REBUILD_CORRECT`, `ELF_OVERLAY_PINS`, `ELF_REBUILD_PINS`,       *)
(*      `ELF_OVERLAY_SAME`, and `ELF_REBUILD_SAME`.                          *)
(*   3. `X64ReaderLoadedIdentity.v`: finite file identity `elf_equal_file`   *)
(*      (extent equality + pointwise equality strictly within `[0, extent)`  *)
(*      without function extensionality), `ELF_EQUAL_FILE_{REFL,SYM,TRANS}`, *)
(*      `ELF_MOVE_AT`, `ELF_MOVE_CHECKER`, `ELF_MOVE_PIECES`, and the full   *)
(*      biconditional finite reconstruction theorem `ELF_REBUILD_RECONSTRUCTS`.*)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats, zero MESON.                                          *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open X64_elf_mapping;;

(* ------------------------------------------------------------------------- *)
(* Helper lemmas on `elf_nth` and `elf_put_slice` (`X64ELFContent.v`)        *)
(* ------------------------------------------------------------------------- *)
let ELF_NTH_NONE_IFF = prove
 (`!(xs:byte8 list) i. elf_nth xs i = NONE <=> LENGTH xs <= i`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN REWRITE_TAC[elf_nth; LENGTH; LE_0] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `k:num` SUBST1_TAC)
    (SPEC `i:num` num_CASES) THENL
   [REWRITE_TAC[LE_SUC_LT; NOT_LT; LE_0; distinctness "option"] THEN
    REWRITE_TAC[LE; NOT_SUC];
    REWRITE_TAC[NOT_SUC; SUC_SUB1; LE_SUC] THEN FIRST_ASSUM MATCH_ACCEPT_TAC]);;

let ELF_NTH_SOME_LT = prove
 (`!(xs:byte8 list) i x. elf_nth xs i = SOME x ==> i < LENGTH xs`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM NOT_LE; GSYM ELF_NTH_NONE_IFF] THEN
  ASM_REWRITE_TAC[distinctness "option"]);;

let elf_put_slice = new_definition
 `elf_put_slice (start:num) (xs:byte8 list) (previous:num->byte8) (p:num) =
    if p < start then previous p else
      match elf_nth xs (p - start) with
      | SOME x -> x
      | NONE -> previous p`;;

let ELF_PUT_HIT = prove
 (`!start xs previous i x.
     elf_nth xs i = SOME x ==>
     elf_put_slice start xs previous (start + i) = x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[elf_put_slice] THEN
  SUBGOAL_THEN `~(start + i < start)` (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[NOT_LT; LE_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN `(start + i) - start = i` SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[ADD_SUB]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let ELF_PUT_BEFORE = prove
 (`!start xs previous p.
     p < start ==> elf_put_slice start xs previous p = previous p`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[elf_put_slice]);;

let ELF_PUT_AFTER = prove
 (`!start xs previous p.
     start + LENGTH xs <= p ==> elf_put_slice start xs previous p = previous p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[elf_put_slice] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `elf_nth (xs:byte8 list) (p - start) = NONE` (fun h -> REWRITE_TAC[h]) THEN
  REWRITE_TAC[ELF_NTH_NONE_IFF] THEN
  SUBGOAL_THEN `start <= p` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `start + LENGTH (xs:byte8 list)` THEN
    ASM_REWRITE_TAC[LE_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN `start + LENGTH (xs:byte8 list) <= start + (p - start)` MP_TAC THENL
   [SUBGOAL_THEN `start + (p - start) = p` SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[ADD_SYM] THEN MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[LE_ADD_LCANCEL]]);;

let ELF_PUT_UNCHANGED = prove
 (`!f pos xs previous p.
     elf_file_at f pos xs /\ previous p = elf_octet f p ==>
     elf_put_slice pos xs previous p = elf_octet f p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[elf_file_at; elf_put_slice] THEN
  STRIP_TAC THEN COND_CASES_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:byte8` ASSUME_TAC)
    (ISPEC `elf_nth (xs:byte8 list) (p - pos)` (cases "option")) THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `pos <= p` ASSUME_TAC THENL
     [UNDISCH_TAC `~(p < pos)` THEN REWRITE_TAC[NOT_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `pos + (p - pos) = p` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[ADD_SYM] THEN MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `elf_octet f (pos + (p - pos)) = x` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[] THEN DISCH_THEN (ACCEPT_TAC o SYM)]]);;

(* ------------------------------------------------------------------------- *)
(* Checker ELF File Predicate and Slice Overlay (`X64ELFContent.v`)          *)
(* ------------------------------------------------------------------------- *)
let elf_checker_file = new_definition
 `elf_checker_file (hdr:byte8 list) (relas:byte8 list) (dyn:byte8 list)
                   (text:byte8 list) (f:elf_file) <=>
    elf_extent f = 2711704 /\
    elf_file_at f 0 hdr /\
    elf_file_at f 2629568 dyn /\
    elf_file_at f 1984 relas /\
    elf_file_at f 1496380 text`;;

let elf_checker_file_bytes = new_definition
 `elf_checker_file_bytes hdr relas dyn text other =
    MK_elf_file 2711704
      (elf_put_slice 2629568 dyn
        (elf_put_slice 1496380 text
          (elf_put_slice 1984 relas
            (elf_put_slice 0 hdr other))))`;;

let ELF_CHECKER_SLICES = prove
 (`!hdr relas dyn text other.
     LENGTH hdr = 680 /\ LENGTH relas = 840 /\
     LENGTH dyn = 416 /\ LENGTH text = 1132694 ==>
     elf_checker_file hdr relas dyn text (elf_checker_file_bytes hdr relas dyn text other)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[elf_checker_file; elf_checker_file_bytes; elf_extent; elf_octet; elf_file_at] THEN
  REPEAT CONJ_TAC THENL
   [(* header 0..680 *)
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `i < 680` ASSUME_TAC THENL
     [SUBGOAL_THEN `680 = LENGTH (hdr:byte8 list)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[]; MATCH_MP_TAC ELF_NTH_SOME_LT THEN EXISTS_TAC `x:byte8` THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[ADD_CLAUSES] THEN
    SUBGOAL_THEN `i < 2629568` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `680` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `i < 1496380` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `680` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `i < 1984` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `680` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_SIMP_TAC[ELF_PUT_BEFORE] THEN
    SUBGOAL_THEN `i = 0 + i` SUBST1_TAC THENL [REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
    MATCH_MP_TAC ELF_PUT_HIT THEN FIRST_ASSUM ACCEPT_TAC;
    (* dynamic 2629568..2629984 *)
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ELF_PUT_HIT THEN FIRST_ASSUM ACCEPT_TAC;
    (* relas 1984..2824 *)
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `i < 840` ASSUME_TAC THENL
     [SUBGOAL_THEN `840 = LENGTH (relas:byte8 list)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[]; MATCH_MP_TAC ELF_NTH_SOME_LT THEN EXISTS_TAC `x:byte8` THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `1984 + i < 2824` ASSUME_TAC THENL
     [SUBGOAL_THEN `2824 = 1984 + 840` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `1984 + i < 2629568` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2824` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `1984 + i < 1496380` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2824` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_SIMP_TAC[ELF_PUT_BEFORE] THEN MATCH_MP_TAC ELF_PUT_HIT THEN FIRST_ASSUM ACCEPT_TAC;
    (* text 1496380..2629074 *)
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `i < 1132694` ASSUME_TAC THENL
     [SUBGOAL_THEN `1132694 = LENGTH (text:byte8 list)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[]; MATCH_MP_TAC ELF_NTH_SOME_LT THEN EXISTS_TAC `x:byte8` THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `1496380 + i < 2629074` ASSUME_TAC THENL
     [SUBGOAL_THEN `2629074 = 1496380 + 1132694` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `1496380 + i < 2629568` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2629074` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_SIMP_TAC[ELF_PUT_BEFORE] THEN MATCH_MP_TAC ELF_PUT_HIT THEN FIRST_ASSUM ACCEPT_TAC]);;

let ELF_CHECKER_BYTES_UNCHANGED = prove
 (`!hdr relas dyn text f p.
     elf_checker_file hdr relas dyn text f ==>
     elf_octet (elf_checker_file_bytes hdr relas dyn text (elf_octet f)) p = elf_octet f p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[elf_checker_file; elf_checker_file_bytes; elf_octet] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC ELF_PUT_UNCHANGED THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ELF_PUT_UNCHANGED THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ELF_PUT_UNCHANGED THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ELF_PUT_UNCHANGED THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REFL_TAC]);;

let ELF_CHECKER_OUTSIDE = prove
 (`!hdr relas dyn text other p.
     LENGTH hdr = 680 /\ LENGTH relas = 840 /\ LENGTH text = 1132694 /\
     ((680 <= p /\ p < 1984) \/ (2824 <= p /\ p < 1496380) \/ (2629074 <= p /\ p < 2629568)) ==>
     elf_octet (elf_checker_file_bytes hdr relas dyn text other) p = other p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  REWRITE_TAC[elf_checker_file_bytes; elf_octet] THEN
  POP_ASSUM (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
              (DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC)) THENL
   [(* 680 <= p < 1984 *)
    SUBGOAL_THEN `p < 2629568` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `1984` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `p < 1496380` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `1984` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_SIMP_TAC[ELF_PUT_BEFORE] THEN
    MATCH_MP_TAC ELF_PUT_AFTER THEN ASM_REWRITE_TAC[ADD_CLAUSES];
    (* 2824 <= p < 1496380 *)
    SUBGOAL_THEN `p < 2629568` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `1496380` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_SIMP_TAC[ELF_PUT_BEFORE] THEN
    SUBGOAL_THEN `1984 + LENGTH (relas:byte8 list) <= p` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `1984 + 840 = 2824` SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
    SUBGOAL_THEN `0 + LENGTH (hdr:byte8 list) <= p` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ADD_CLAUSES] THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2824` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_SIMP_TAC[ELF_PUT_AFTER];
    (* 2629074 <= p < 2629568 *)
    ASM_SIMP_TAC[ELF_PUT_BEFORE] THEN
    SUBGOAL_THEN `1496380 + LENGTH (text:byte8 list) <= p` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `1496380 + 1132694 = 2629074` SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
    SUBGOAL_THEN `1984 + LENGTH (relas:byte8 list) <= p` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2629074` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `0 + LENGTH (hdr:byte8 list) <= p` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ADD_CLAUSES] THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2629074` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_SIMP_TAC[ELF_PUT_AFTER]]);;

(* ------------------------------------------------------------------------- *)
(* Sparse File Overlays (`X64ELFSparse.v`)                                   *)
(* ------------------------------------------------------------------------- *)
let elf_present = new_definition
 `elf_present (f:elf_file) (x:num#(byte8 list)) <=> elf_file_at f (FST x) (SND x)`;;

let elf_piece_limit = new_definition
 `elf_piece_limit (x:num#(byte8 list)) = FST x + LENGTH (SND x)`;;

let elf_room = new_definition
 `elf_room (x:num#(byte8 list)) <=>
    (680 <= FST x /\ elf_piece_limit x <= 1984) \/
    (2824 <= FST x /\ elf_piece_limit x <= 12400) \/
    (1454308 <= FST x /\ elf_piece_limit x <= 1496380) \/
    (2629074 <= FST x /\ elf_piece_limit x <= 2629568)`;;

let elf_check_from = new_recursive_definition list_RECURSION
 `(!cursor. elf_check_from cursor [] <=> T) /\
  (!cursor x rest.
     elf_check_from cursor (CONS x rest) <=>
       cursor <= FST x /\ elf_room x /\ elf_check_from (elf_piece_limit x) rest)`;;

let elf_overlay = new_recursive_definition list_RECURSION
 `(!other. elf_overlay [] other = other) /\
  (!x rest other.
     elf_overlay (CONS x rest) other =
       elf_put_slice (FST x) (SND x) (elf_overlay rest other))`;;

let elf_rebuild = new_definition
 `elf_rebuild hdr relas dyn text xs other =
    elf_checker_file_bytes hdr relas dyn text (elf_overlay xs other)`;;

let ELF_OVERLAY_HIT = prove
 (`!xs cursor other a bs.
     elf_check_from cursor xs /\ MEM (a, bs) xs ==>
     cursor <= a /\ elf_room (a, bs) /\
     (!i v. elf_nth bs i = SOME v ==> elf_overlay xs other (a + i) = v)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; elf_check_from; elf_overlay] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
               (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
   [(* head match *)
    POP_ASSUM (MP_TAC o SYM) THEN DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC (REWRITE_RULE[FST; SND]) THEN
    ASM_REWRITE_TAC[FST; SND] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ELF_PUT_HIT THEN FIRST_ASSUM ACCEPT_TAC;
    (* tail match *)
    FIRST_X_ASSUM (MP_TAC o SPECL [`elf_piece_limit h`; `other:num->byte8`; `a:num`; `bs:byte8 list`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `cursor <= a` ASSUME_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `elf_piece_limit h` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `FST (h:num#byte8 list)` THEN
        ASM_REWRITE_TAC[elf_piece_limit; LE_ADD];
        FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `FST (h:num#byte8 list) + LENGTH (SND (h:num#byte8 list)) <= a + i` ASSUME_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `a:num` THEN CONJ_TAC THENL
       [UNDISCH_TAC `elf_piece_limit h <= a` THEN REWRITE_TAC[elf_piece_limit] THEN DISCH_THEN ACCEPT_TAC;
        REWRITE_TAC[LE_ADD]]; ALL_TAC] THEN
    ASM_SIMP_TAC[ELF_PUT_AFTER]]);;

let ELF_REBUILD_CORRECT = prove
 (`!hdr relas dyn text xs other.
     LENGTH hdr = 680 /\ LENGTH relas = 840 /\
     LENGTH dyn = 416 /\ LENGTH text = 1132694 /\
     elf_check_from 0 xs ==>
     ALL (elf_present (elf_rebuild hdr relas dyn text xs other)) xs`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN GEN_TAC THEN
  DISCH_THEN (fun hmem ->
    MP_TAC (ISPEC `x:num#byte8 list` PAIR_SURJECTIVE) THEN
    DISCH_THEN (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:byte8 list` (fun heq ->
      ASSUME_TAC (REWRITE_RULE[heq] hmem) THEN REWRITE_TAC[heq])))) THEN
  REWRITE_TAC[elf_present; elf_file_at; elf_rebuild; elf_checker_file_bytes; elf_extent; FST; SND] THEN
  MP_TAC (SPECL [`xs:(num#byte8 list) list`; `0`; `other:num->byte8`; `a:num`; `b:byte8 list`]
            ELF_OVERLAY_HIT) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[elf_room; elf_piece_limit; FST; SND] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [POP_ASSUM (K ALL_TAC) THEN
    POP_ASSUM (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
                (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
                  (DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC))) THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `1984` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `12400` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `1496380` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2629568` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV];
    X_GEN_TAC `i:num` THEN X_GEN_TAC `v:byte8` THEN DISCH_TAC THEN
    SUBGOAL_THEN `i < LENGTH (b:byte8 list)` ASSUME_TAC THENL
     [MATCH_MP_TAC ELF_NTH_SOME_LT THEN EXISTS_TAC `v:byte8` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `a + i < a + LENGTH (b:byte8 list)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LT_ADD_LCANCEL]; ALL_TAC] THEN
    SUBGOAL_THEN `(680 <= a + i /\ a + i < 1984) \/
                  (2824 <= a + i /\ a + i < 1496380) \/
                  (2629074 <= a + i /\ a + i < 2629568)` ASSUME_TAC THENL
     [UNDISCH_TAC `(680 <= a /\ a + LENGTH (b:byte8 list) <= 1984) \/
                   (2824 <= a /\ a + LENGTH (b:byte8 list) <= 12400) \/
                   (1454308 <= a /\ a + LENGTH (b:byte8 list) <= 1496380) \/
                   (2629074 <= a /\ a + LENGTH (b:byte8 list) <= 2629568)` THEN
      DISCH_THEN (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
                   (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
                     (DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC))) THENL
       [DISJ1_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[LE_ADD];
          MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `a + LENGTH (b:byte8 list)` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        DISJ2_TAC THEN DISJ1_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[LE_ADD];
          MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `12400` THEN CONJ_TAC THENL
           [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `a + LENGTH (b:byte8 list)` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            CONV_TAC NUM_REDUCE_CONV]];
        DISJ2_TAC THEN DISJ1_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `1454308` THEN CONJ_TAC THENL
           [CONV_TAC NUM_REDUCE_CONV;
            MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[LE_ADD]];
          MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `a + LENGTH (b:byte8 list)` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        DISJ2_TAC THEN DISJ2_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[LE_ADD];
          MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `a + LENGTH (b:byte8 list)` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
      ALL_TAC] THEN
    MP_TAC (SPECL [`hdr:byte8 list`; `relas:byte8 list`; `dyn:byte8 list`; `text:byte8 list`;
                   `elf_overlay xs other`; `a + i`] ELF_CHECKER_OUTSIDE) THEN
    ASM_REWRITE_TAC[elf_checker_file_bytes] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let ELF_OVERLAY_PINS = prove
 (`!xs cursor other p.
     elf_check_from cursor xs /\ 12400 <= p /\ p < 1454308 ==>
     elf_overlay xs other p = other p`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[elf_check_from; elf_overlay; elf_room; elf_piece_limit] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2
        (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
          (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
            (DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC)))
        ASSUME_TAC))
    STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN `FST (h:num#byte8 list) + LENGTH (SND (h:num#byte8 list)) <= p` ASSUME_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `12400` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `1984` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_SIMP_TAC[ELF_PUT_AFTER] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `FST (h:num#byte8 list) + LENGTH (SND (h:num#byte8 list))` THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `FST (h:num#byte8 list) + LENGTH (SND (h:num#byte8 list)) <= p` ASSUME_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `12400` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[ELF_PUT_AFTER] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `FST (h:num#byte8 list) + LENGTH (SND (h:num#byte8 list))` THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `p < FST (h:num#byte8 list)` ASSUME_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `1454308` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[ELF_PUT_BEFORE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `FST (h:num#byte8 list) + LENGTH (SND (h:num#byte8 list))` THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `p < FST (h:num#byte8 list)` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `1454308` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2629074` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_SIMP_TAC[ELF_PUT_BEFORE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `FST (h:num#byte8 list) + LENGTH (SND (h:num#byte8 list))` THEN ASM_REWRITE_TAC[]]]);;

let ELF_REBUILD_PINS = prove
 (`!hdr relas dyn text xs other p.
     LENGTH hdr = 680 /\ LENGTH relas = 840 /\ LENGTH text = 1132694 /\
     elf_check_from 0 xs /\ 12400 <= p /\ p < 1454308 ==>
     elf_octet (elf_rebuild hdr relas dyn text xs other) p = other p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[elf_rebuild] THEN
  SUBGOAL_THEN `2824 <= p /\ p < 1496380` ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `12400` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `1454308` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `elf_octet (elf_checker_file_bytes hdr relas dyn text (elf_overlay xs other)) p =
                elf_overlay xs other p` SUBST1_TAC THENL
   [MATCH_MP_TAC ELF_CHECKER_OUTSIDE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ELF_OVERLAY_PINS THEN EXISTS_TAC `0` THEN ASM_REWRITE_TAC[]]);;

let ELF_OVERLAY_SAME = prove
 (`!xs f p. ALL (elf_present f) xs ==> elf_overlay xs (elf_octet f) p = elf_octet f p`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; elf_overlay; elf_present] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ELF_PUT_UNCHANGED THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let ELF_REBUILD_SAME = prove
 (`!hdr relas dyn text xs f p.
     elf_checker_file hdr relas dyn text f /\ ALL (elf_present f) xs ==>
     elf_octet (elf_rebuild hdr relas dyn text xs (elf_octet f)) p = elf_octet f p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[elf_rebuild; elf_checker_file_bytes; elf_octet] THEN
  UNDISCH_TAC `elf_checker_file hdr relas dyn text f` THEN
  REWRITE_TAC[elf_checker_file] THEN STRIP_TAC THEN
  MATCH_MP_TAC ELF_PUT_UNCHANGED THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ELF_PUT_UNCHANGED THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ELF_PUT_UNCHANGED THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ELF_PUT_UNCHANGED THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ELF_OVERLAY_SAME THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Finite File Identity & Reconstruction (`X64ReaderLoadedIdentity.v`)       *)
(* ------------------------------------------------------------------------- *)
let elf_equal_file = new_definition
 `elf_equal_file (g:elf_file) (f:elf_file) <=>
    elf_extent g = elf_extent f /\
    (!p. p < elf_extent g ==> elf_octet g p = elf_octet f p)`;;

let ELF_EQUAL_FILE_REFL = prove
 (`!f. elf_equal_file f f`,
  REWRITE_TAC[elf_equal_file]);;

let ELF_EQUAL_FILE_SYM = prove
 (`!g f. elf_equal_file g f ==> elf_equal_file f g`,
  REWRITE_TAC[elf_equal_file] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let ELF_EQUAL_FILE_TRANS = prove
 (`!f g h. elf_equal_file f g /\ elf_equal_file g h ==> elf_equal_file f h`,
  REWRITE_TAC[elf_equal_file] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[];
    TRANS_TAC EQ_TRANS `elf_octet g p` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN `elf_extent f = elf_extent g` (fun eq -> REWRITE_TAC[GSYM eq]) THEN
      FIRST_ASSUM ACCEPT_TAC]]);;

let ELF_MOVE_AT = prove
 (`!g f pos xs. elf_equal_file g f /\ elf_file_at g pos xs ==> elf_file_at f pos xs`,
  REWRITE_TAC[elf_equal_file; elf_file_at] THEN REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `elf_extent g = elf_extent f` (fun eq -> REWRITE_TAC[GSYM eq]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN `i < LENGTH (xs:byte8 list)` ASSUME_TAC THENL
     [MATCH_MP_TAC ELF_NTH_SOME_LT THEN EXISTS_TAC `x:byte8` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `pos + i < elf_extent g` ASSUME_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `pos + LENGTH (xs:byte8 list)` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `elf_octet g (pos + i)` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      UNDISCH_TAC `!p. p < elf_extent g ==> elf_octet g p = elf_octet f p` THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

let ELF_MOVE_CHECKER = prove
 (`!hdr relas dyn text g f.
     elf_equal_file g f /\ elf_checker_file hdr relas dyn text g ==>
     elf_checker_file hdr relas dyn text f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[elf_checker_file] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `elf_equal_file g f` THEN REWRITE_TAC[elf_equal_file] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC ELF_MOVE_AT THEN EXISTS_TAC `g:elf_file` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC ELF_MOVE_AT THEN EXISTS_TAC `g:elf_file` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC ELF_MOVE_AT THEN EXISTS_TAC `g:elf_file` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC ELF_MOVE_AT THEN EXISTS_TAC `g:elf_file` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let ELF_MOVE_PIECES = prove
 (`!xs g f. elf_equal_file g f /\ ALL (elf_present g) xs ==> ALL (elf_present f) xs`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[elf_present] THEN MATCH_MP_TAC ELF_MOVE_AT THEN EXISTS_TAC `g:elf_file` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `ALL (elf_present g) xs` THEN REWRITE_TAC[GSYM ALL_MEM; elf_present] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let ELF_REBUILD_RECONSTRUCTS = prove
 (`!hdr relas dyn text xs f.
     LENGTH hdr = 680 /\ LENGTH relas = 840 /\
     LENGTH dyn = 416 /\ LENGTH text = 1132694 /\
     elf_check_from 0 xs ==>
     (elf_equal_file (elf_rebuild hdr relas dyn text xs (elf_octet f)) f <=>
      elf_checker_file hdr relas dyn text f /\ ALL (elf_present f) xs)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC ELF_MOVE_CHECKER THEN
      EXISTS_TAC `elf_rebuild hdr relas dyn text xs (elf_octet f)` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[elf_rebuild] THEN MATCH_MP_TAC ELF_CHECKER_SLICES THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC ELF_MOVE_PIECES THEN
      EXISTS_TAC `elf_rebuild hdr relas dyn text xs (elf_octet f)` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC ELF_REBUILD_CORRECT THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    STRIP_TAC THEN REWRITE_TAC[elf_equal_file] THEN CONJ_TAC THENL
     [REWRITE_TAC[elf_rebuild; elf_checker_file_bytes; elf_extent] THEN
      UNDISCH_TAC `elf_checker_file hdr relas dyn text f` THEN
      REWRITE_TAC[elf_checker_file] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC ELF_REBUILD_SAME THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_elf_sparse_theorems =
 [ "ELF_NTH_NONE_IFF", ELF_NTH_NONE_IFF;
   "ELF_NTH_SOME_LT", ELF_NTH_SOME_LT;
   "ELF_PUT_HIT", ELF_PUT_HIT;
   "ELF_PUT_BEFORE", ELF_PUT_BEFORE;
   "ELF_PUT_AFTER", ELF_PUT_AFTER;
   "ELF_PUT_UNCHANGED", ELF_PUT_UNCHANGED;
   "ELF_CHECKER_SLICES", ELF_CHECKER_SLICES;
   "ELF_CHECKER_BYTES_UNCHANGED", ELF_CHECKER_BYTES_UNCHANGED;
   "ELF_CHECKER_OUTSIDE", ELF_CHECKER_OUTSIDE;
   "ELF_OVERLAY_HIT", ELF_OVERLAY_HIT;
   "ELF_REBUILD_CORRECT", ELF_REBUILD_CORRECT;
   "ELF_OVERLAY_PINS", ELF_OVERLAY_PINS;
   "ELF_REBUILD_PINS", ELF_REBUILD_PINS;
   "ELF_OVERLAY_SAME", ELF_OVERLAY_SAME;
   "ELF_REBUILD_SAME", ELF_REBUILD_SAME;
   "ELF_EQUAL_FILE_REFL", ELF_EQUAL_FILE_REFL;
   "ELF_EQUAL_FILE_SYM", ELF_EQUAL_FILE_SYM;
   "ELF_EQUAL_FILE_TRANS", ELF_EQUAL_FILE_TRANS;
   "ELF_MOVE_AT", ELF_MOVE_AT;
   "ELF_MOVE_CHECKER", ELF_MOVE_CHECKER;
   "ELF_MOVE_PIECES", ELF_MOVE_PIECES;
   "ELF_REBUILD_RECONSTRUCTS", ELF_REBUILD_RECONSTRUCTS ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 ELF sparse theorem: " ^ name);
      Printf.printf "[X64 ELF SPARSE VERIFIED] %s\n%!" name)
    x64_elf_sparse_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_elf_sparse";;
