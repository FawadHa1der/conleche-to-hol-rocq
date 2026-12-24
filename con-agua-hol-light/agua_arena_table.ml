(* ========================================================================= *)
(* agua_arena_table.ml: Faithful HOL Light port of `AguaLArenaTable.v`       *)
(* (finite observational model of con-ron `Tbl`: ordered nodes, separate     *)
(* derived column, and key-to-handle lookup), plus fixed-width `word64` and  *)
(* `handle32` equality laws connecting to `X64_words` and `Agua_arena_schema`*)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel (`arith.ml` +   *)
(* `calc_num.ml` + `lists.ml`), zero extra axioms, zero cheats.              *)
(* ========================================================================= *)
open X64_words;;
open Agua_arena_schema;;

let arena_table_INDUCT, arena_table_RECURSION = define_type
  "arena_table = MK_arena_table (A list) (D list) ((A#I) list)";;

let arena_tbl_nodes = new_recursive_definition arena_table_RECURSION
  `arena_tbl_nodes (MK_arena_table ns ds es) = ns`;;

let arena_tbl_derived = new_recursive_definition arena_table_RECURSION
  `arena_tbl_derived (MK_arena_table ns ds es) = ds`;;

let arena_tbl_entries = new_recursive_definition arena_table_RECURSION
  `arena_tbl_entries (MK_arena_table ns ds es) = es`;;

let arena_tbl_empty = new_definition
  `arena_tbl_empty = MK_arena_table [] [] []`;;

let arena_tbl_find_entry = new_recursive_definition list_RECURSION
 `(!eq key. arena_tbl_find_entry eq key [] = NONE) /\
  (!eq key p rest. arena_tbl_find_entry eq key (CONS p rest) =
     if eq key (FST p) then SOME (SND p) else arena_tbl_find_entry eq key rest)`;;

let arena_tbl_put_entry = new_definition
 `arena_tbl_put_entry eq key value xs =
    CONS (key, value) (FILTER (\p. ~(eq (FST p) key)) xs)`;;

let arena_tbl_find = new_definition
 `arena_tbl_find eq t key = arena_tbl_find_entry eq key (arena_tbl_entries t)`;;

let arena_tbl_push = new_definition
 `arena_tbl_push eq t a d i =
    MK_arena_table (APPEND (arena_tbl_nodes t) [a])
                   (APPEND (arena_tbl_derived t) [d])
                   (arena_tbl_put_entry eq a i (arena_tbl_entries t))`;;

let arena_eqb_law = new_definition
 `arena_eqb_law (eq:A->A->bool) <=> !a b. eq a b <=> a = b`;;

let ARENA_EQB_REFL = prove
 (`!(eq:A->A->bool) a. arena_eqb_law eq ==> eq a a`,
  REWRITE_TAC[arena_eqb_law] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let ARENA_EQB_DIFFERENT = prove
 (`!(eq:A->A->bool) a b. arena_eqb_law eq /\ ~(a = b) ==> ~(eq a b)`,
  REWRITE_TAC[arena_eqb_law] THEN ASM_MESON_TAC[]);;

let ARENA_TBL_FIND_FILTERED = prove
 (`!(eq:A->A->bool) key nw (xs:(A#I) list).
     arena_eqb_law eq /\ ~(key = nw) ==>
     arena_tbl_find_entry eq key (FILTER (\p. ~(eq (FST p) nw)) xs) =
     arena_tbl_find_entry eq key xs`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[FILTER; arena_tbl_find_entry];
    STRIP_TAC THEN REWRITE_TAC[FILTER] THEN
    ASM_CASES_TAC `(eq:A->A->bool) (FST (h:A#I)) nw` THEN ASM_REWRITE_TAC[arena_tbl_find_entry] THENL
     [SUBGOAL_THEN `FST (h:A#I) = nw` SUBST1_TAC THENL
       [ASM_MESON_TAC[arena_eqb_law]; ALL_TAC] THEN
      SUBGOAL_THEN `~((eq:A->A->bool) key nw)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[arena_eqb_law]; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let ARENA_TBL_FIND_INSERT = prove
 (`!(eq:A->A->bool) key nw (value:I) (xs:(A#I) list).
     arena_eqb_law eq ==>
     arena_tbl_find_entry eq key (arena_tbl_put_entry eq nw value xs) =
     if eq key nw then SOME value else arena_tbl_find_entry eq key xs`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[arena_tbl_put_entry; arena_tbl_find_entry; FST; SND] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC ARENA_TBL_FIND_FILTERED THEN
  ASM_MESON_TAC[arena_eqb_law]);;

let ARENA_TBL_FIND_PUSH = prove
 (`!(eq:A->A->bool) (t:(A,D,I) arena_table) a d i key.
     arena_eqb_law eq ==>
     arena_tbl_find eq (arena_tbl_push eq t a d i) key =
     if eq key a then SOME i else arena_tbl_find eq t key`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[arena_tbl_find; arena_tbl_push; arena_tbl_entries] THEN
  MATCH_MP_TAC ARENA_TBL_FIND_INSERT THEN FIRST_ASSUM ACCEPT_TAC);;

let ARENA_TBL_PUSH_NODES = prove
 (`!(eq:A->A->bool) (t:(A,D,I) arena_table) a d i.
     arena_tbl_nodes (arena_tbl_push eq t a d i) = APPEND (arena_tbl_nodes t) [a]`,
  REWRITE_TAC[arena_tbl_push; arena_tbl_nodes]);;

let ARENA_TBL_PUSH_DERIVED = prove
 (`!(eq:A->A->bool) (t:(A,D,I) arena_table) a d i.
     arena_tbl_derived (arena_tbl_push eq t a d i) = APPEND (arena_tbl_derived t) [d]`,
  REWRITE_TAC[arena_tbl_push; arena_tbl_derived]);;

let ARENA_TBL_PUSH_SIZE = prove
 (`!(eq:A->A->bool) (t:(A,D,I) arena_table) a d i.
     LENGTH (arena_tbl_nodes (arena_tbl_push eq t a d i)) = SUC (LENGTH (arena_tbl_nodes t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ARENA_TBL_PUSH_NODES; LENGTH_APPEND; LENGTH] THEN
  REWRITE_TAC[ADD_CLAUSES]);;

(* Fixed-width word64 and handle32 key equality laws *)
let w64_eqb = new_definition `w64_eqb a b <=> U64 a = U64 b`;;
let h32_eqb = new_definition `h32_eqb a b <=> HU32 a = HU32 b`;;

let ARENA_W64_EQB_LAW = prove
 (`arena_eqb_law w64_eqb`,
  REWRITE_TAC[arena_eqb_law; w64_eqb; GSYM W64_EQ_IFF]);;

let ARENA_H32_EQB_LAW = prove
 (`arena_eqb_law h32_eqb`,
  REWRITE_TAC[arena_eqb_law; h32_eqb] THEN REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN (MP_TAC o AP_TERM `H32`) THEN REWRITE_TAC[H32_HU32];
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let agua_arena_table_theorems = [
  "ARENA_EQB_REFL", ARENA_EQB_REFL;
  "ARENA_EQB_DIFFERENT", ARENA_EQB_DIFFERENT;
  "ARENA_TBL_FIND_FILTERED", ARENA_TBL_FIND_FILTERED;
  "ARENA_TBL_FIND_INSERT", ARENA_TBL_FIND_INSERT;
  "ARENA_TBL_FIND_PUSH", ARENA_TBL_FIND_PUSH;
  "ARENA_TBL_PUSH_NODES", ARENA_TBL_PUSH_NODES;
  "ARENA_TBL_PUSH_DERIVED", ARENA_TBL_PUSH_DERIVED;
  "ARENA_TBL_PUSH_SIZE", ARENA_TBL_PUSH_SIZE;
  "ARENA_W64_EQB_LAW", ARENA_W64_EQB_LAW;
  "ARENA_H32_EQB_LAW", ARENA_H32_EQB_LAW;
];;

let () =
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Nonclosed ConAgua arena table theorem: " ^ name);
    Printf.printf "[AGUA ARENA TABLE VERIFIED] %s\n%!" name
  ) agua_arena_table_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in agua_arena_table";;
