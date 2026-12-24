(* ========================================================================= *)
(* agua_arena_table_map.ml: Faithful HOL Light port of `AguaLArenaTableMap.v`*)
(* (representation maps for the pinned `Tbl` interface: key & derived maps   *)
(* preserve handles and commute with lookup, push, lengths, and indexed      *)
(* access whenever key equality agrees).                                     *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats.                                                      *)
(* ========================================================================= *)
open Agua_l_syntax;;
open Agua_arena_table;;

let option_map = new_recursive_definition option_RECURSION
 `(!f. option_map f NONE = NONE) /\
  (!f x. option_map f (SOME x) = SOME (f x))`;;

let arena_map_entries = new_definition
 `arena_map_entries (keyMap:A->B) (xs:(A#I) list) =
    MAP (\entry. (keyMap (FST entry), SND entry)) xs`;;

let arena_table_map = new_definition
 `arena_table_map (keyMap:A->B) (dataMap:D->E) (tb:(A,D,I) arena_table) =
    MK_arena_table (MAP keyMap (arena_tbl_nodes tb))
                   (MAP dataMap (arena_tbl_derived tb))
                   (arena_map_entries keyMap (arena_tbl_entries tb))`;;

let ARENA_MAP_ENTRIES_FIND = prove
 (`!(keyMap:A->B) eqA eqB key (xs:(A#I) list).
     (!x y. eqB (keyMap x) (keyMap y) <=> eqA x y) ==>
     arena_tbl_find_entry eqB (keyMap key) (arena_map_entries keyMap xs) =
     arena_tbl_find_entry eqA key xs`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[arena_map_entries; MAP; arena_tbl_find_entry];
    DISCH_TAC THEN REWRITE_TAC[arena_map_entries; MAP; arena_tbl_find_entry; FST; SND] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM (MP_TAC o MATCH_MP (TAUT `(p ==> q) ==> p ==> q`)) THEN
    REWRITE_TAC[arena_map_entries] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let ARENA_MAP_ENTRIES_FILTER = prove
 (`!(keyMap:A->B) eqA eqB key (xs:(A#I) list).
     (!x y. eqB (keyMap x) (keyMap y) <=> eqA x y) ==>
     arena_map_entries keyMap (FILTER (\entry. ~(eqA (FST entry) key)) xs) =
     FILTER (\entry. ~(eqB (FST entry) (keyMap key))) (arena_map_entries keyMap xs)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[arena_map_entries; MAP; FILTER];
    DISCH_TAC THEN REWRITE_TAC[arena_map_entries; FILTER; MAP; FST; SND] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [REWRITE_TAC[MAP] THEN AP_TERM_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM arena_map_entries] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let ARENA_MAP_ENTRIES_PUT = prove
 (`!(keyMap:A->B) eqA eqB key (h:I) (xs:(A#I) list).
     (!x y. eqB (keyMap x) (keyMap y) <=> eqA x y) ==>
     arena_map_entries keyMap (arena_tbl_put_entry eqA key h xs) =
     arena_tbl_put_entry eqB (keyMap key) h (arena_map_entries keyMap xs)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[arena_tbl_put_entry; arena_map_entries; MAP; FST; SND] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM arena_map_entries] THEN
  MATCH_MP_TAC ARENA_MAP_ENTRIES_FILTER THEN FIRST_ASSUM ACCEPT_TAC);;

let ARENA_TABLE_MAP_EMPTY = prove
 (`!(keyMap:A->B) (dataMap:D->E).
     arena_table_map keyMap dataMap (arena_tbl_empty:(A,D,I) arena_table) =
     (arena_tbl_empty:(B,E,I) arena_table)`,
  REWRITE_TAC[arena_table_map; arena_tbl_empty; arena_tbl_nodes; arena_tbl_derived;
    arena_tbl_entries; arena_map_entries; MAP]);;

let ARENA_TABLE_MAP_FIND = prove
 (`!(keyMap:A->B) (dataMap:D->E) eqA eqB (tb:(A,D,I) arena_table) key.
     (!x y. eqB (keyMap x) (keyMap y) <=> eqA x y) ==>
     arena_tbl_find eqB (arena_table_map keyMap dataMap tb) (keyMap key) =
     arena_tbl_find eqA tb key`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[arena_tbl_find; arena_table_map; arena_tbl_entries] THEN
  MATCH_MP_TAC ARENA_MAP_ENTRIES_FIND THEN FIRST_ASSUM ACCEPT_TAC);;

let ARENA_TABLE_MAP_PUSH = prove
 (`!(keyMap:A->B) (dataMap:D->E) eqA eqB (tb:(A,D,I) arena_table) key d h.
     (!x y. eqB (keyMap x) (keyMap y) <=> eqA x y) ==>
     arena_table_map keyMap dataMap (arena_tbl_push eqA tb key d h) =
     arena_tbl_push eqB (arena_table_map keyMap dataMap tb) (keyMap key) (dataMap d) h`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[arena_table_map; arena_tbl_push; arena_tbl_nodes; arena_tbl_derived;
    arena_tbl_entries; MAP_APPEND; MAP] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC ARENA_MAP_ENTRIES_PUT THEN FIRST_ASSUM ACCEPT_TAC);;

let ARENA_TABLE_MAP_NODES_LENGTH = prove
 (`!(keyMap:A->B) (dataMap:D->E) (tb:(A,D,I) arena_table).
     LENGTH (arena_tbl_nodes (arena_table_map keyMap dataMap tb)) =
     LENGTH (arena_tbl_nodes tb)`,
  REWRITE_TAC[arena_table_map; arena_tbl_nodes; LENGTH_MAP]);;

let ARENA_TABLE_MAP_DERIVED_LENGTH = prove
 (`!(keyMap:A->B) (dataMap:D->E) (tb:(A,D,I) arena_table).
     LENGTH (arena_tbl_derived (arena_table_map keyMap dataMap tb)) =
     LENGTH (arena_tbl_derived tb)`,
  REWRITE_TAC[arena_table_map; arena_tbl_derived; LENGTH_MAP]);;

let L_GET_N_MAP = prove
 (`!(f:A->B) xs i. l_get_n (MAP f xs) i = option_map f (l_get_n xs i)`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MAP; l_get_n; option_map];
    GEN_TAC THEN REWRITE_TAC[MAP; l_get_n] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[option_map]]);;

let ARENA_TABLE_MAP_NODE = prove
 (`!(keyMap:A->B) (dataMap:D->E) (tb:(A,D,I) arena_table) i.
     l_get_n (arena_tbl_nodes (arena_table_map keyMap dataMap tb)) i =
     option_map keyMap (l_get_n (arena_tbl_nodes tb) i)`,
  REWRITE_TAC[arena_table_map; arena_tbl_nodes; L_GET_N_MAP]);;

let ARENA_TABLE_MAP_DERIVED_ROW = prove
 (`!(keyMap:A->B) (dataMap:D->E) (tb:(A,D,I) arena_table) i.
     l_get_n (arena_tbl_derived (arena_table_map keyMap dataMap tb)) i =
     option_map dataMap (l_get_n (arena_tbl_derived tb) i)`,
  REWRITE_TAC[arena_table_map; arena_tbl_derived; L_GET_N_MAP]);;

let ARENA_TABLE_MAP_DERIVED_AT = prove
 (`!(keyMap:A->B) (dataMap:D->E) (tb:(A,D,I) arena_table) fallback i.
     l_get_d (dataMap fallback) (arena_tbl_derived (arena_table_map keyMap dataMap tb)) i =
     dataMap (l_get_d fallback (arena_tbl_derived tb) i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[l_get_d; ARENA_TABLE_MAP_DERIVED_ROW] THEN
  STRUCT_CASES_TAC (ISPEC `l_get_n (arena_tbl_derived (tb:(A,D,I) arena_table)) i` (cases "option")) THEN
  REWRITE_TAC[option_map]);;

let agua_arena_table_map_theorems = [
  "ARENA_MAP_ENTRIES_FIND", ARENA_MAP_ENTRIES_FIND;
  "ARENA_MAP_ENTRIES_FILTER", ARENA_MAP_ENTRIES_FILTER;
  "ARENA_MAP_ENTRIES_PUT", ARENA_MAP_ENTRIES_PUT;
  "ARENA_TABLE_MAP_EMPTY", ARENA_TABLE_MAP_EMPTY;
  "ARENA_TABLE_MAP_FIND", ARENA_TABLE_MAP_FIND;
  "ARENA_TABLE_MAP_PUSH", ARENA_TABLE_MAP_PUSH;
  "ARENA_TABLE_MAP_NODES_LENGTH", ARENA_TABLE_MAP_NODES_LENGTH;
  "ARENA_TABLE_MAP_DERIVED_LENGTH", ARENA_TABLE_MAP_DERIVED_LENGTH;
  "L_GET_N_MAP", L_GET_N_MAP;
  "ARENA_TABLE_MAP_NODE", ARENA_TABLE_MAP_NODE;
  "ARENA_TABLE_MAP_DERIVED_ROW", ARENA_TABLE_MAP_DERIVED_ROW;
  "ARENA_TABLE_MAP_DERIVED_AT", ARENA_TABLE_MAP_DERIVED_AT;
];;

let () =
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Nonclosed ConAgua arena table map theorem: " ^ name);
    Printf.printf "[AGUA ARENA TABLE MAP VERIFIED] %s\n%!" name
  ) agua_arena_table_map_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in agua_arena_table_map";;
