(* A checked finite branching bound for the exact ground-hoist closure. *)
open Con_leche;;
open Level_compare;;
open Source_table_flatten;;
open Source_hoist_index;;
let SOURCE_HOIST_DEGREE = new_definition
 `source_hoistDegree ds i=ITLIST MAX(MAP(\k. LENGTH(source_hoistEdges ds i k))(list_of_seq I(LENGTH ds)))0`;;
let SOURCE_MAX_MEMBER = prove
 (`!xs n. MEM n xs ==> n<=ITLIST MAX xs 0`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM;ITLIST;UC_LE_MAX] THEN ASM_MESON_TAC[LE_REFL]);;
let SOURCE_HOIST_EDGE_LENGTH = prove
 (`!ds i k. k<LENGTH ds ==> LENGTH(source_hoistEdges ds i k)<=source_hoistDegree ds i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_HOIST_DEGREE] THEN MATCH_MP_TAC SOURCE_MAX_MEMBER THEN
  REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[SOURCE_INDEX_RANGE_MEM]);;
let SOURCE_HOIST_GRAPH_BOUND = prove
 (`!ds i k. k<LENGTH ds ==>
   ALL(\j. j<LENGTH ds)(source_hoistEdges ds i k) /\ LENGTH(source_hoistEdges ds i k)<=source_hoistDegree ds i`,
  SIMP_TAC[SOURCE_HOIST_EDGES_BOUND;SOURCE_HOIST_EDGE_LENGTH]);;
let source_hoist_degree_theorems = [
 "SOURCE_MAX_MEMBER",SOURCE_MAX_MEMBER;
 "SOURCE_HOIST_EDGE_LENGTH",SOURCE_HOIST_EDGE_LENGTH;
 "SOURCE_HOIST_GRAPH_BOUND",SOURCE_HOIST_GRAPH_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOIST DEGREE VERIFIED] %s\n%!" name)source_hoist_degree_theorems;;
