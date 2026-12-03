(* Dependency-aware bulk substitution commutes with the exact source shift,
   including recursive substitution inside earlier replacements. *)
open Con_leche;;
open Source_list_inst;;
open Source_depth_shift;;
let SOURCE_TAKE_MAP = prove
 (`!xs:A list. !f:A->B. !n. source_take n(MAP f xs)=MAP f(source_take n xs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_TAKE;MAP] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[MAP]);;
let SOURCE_DEPTH_NTH = prove
 (`!xs n p. source_nth n(MAP(source_depthShift p)xs)=source_depthShift p(source_nth n xs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_NTH;MAP;SOURCE_DEPTH_SHIFT] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_DEPTH_INST_WALK = prove
 (`!e p count f g d. (!k n. g k n=source_depthShift p(f k n)) ==>
   source_instWalk g count(source_depthShift p e)d=source_depthShift p(source_instWalk f count e d)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_INST_WALK] THEN REPEAT STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_INST_WALK]) THEN
  ASM_SIMP_TAC[]);;
let SOURCE_DEPTH_INST_BOUNDED = prove
 (`!fuel p vs e d. source_instBounded fuel(MAP(source_depthShift p)vs)(source_depthShift p e)d=
   source_depthShift p(source_instBounded fuel vs e d)`,
  INDUCT_TAC THEN REWRITE_TAC[SOURCE_INST_BOUNDED] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LENGTH_MAP] THEN MATCH_MP_TAC SOURCE_DEPTH_INST_WALK THEN
  ASM_REWRITE_TAC[SOURCE_TAKE_MAP;SOURCE_DEPTH_NTH]);;
let SOURCE_DEPTH_INSTANTIATE_LIST = prove
 (`!p vs e d. source_instantiateList(MAP(source_depthShift p)vs)(source_depthShift p e)d=
   source_depthShift p(source_instantiateList vs e d)`,
  REWRITE_TAC[SOURCE_INSTANTIATE_LIST;LENGTH_MAP;SOURCE_DEPTH_INST_BOUNDED]);;
let source_shift_bulk_theorems = [
 "SOURCE_TAKE_MAP",SOURCE_TAKE_MAP;
 "SOURCE_DEPTH_NTH",SOURCE_DEPTH_NTH;
 "SOURCE_DEPTH_INST_WALK",SOURCE_DEPTH_INST_WALK;
 "SOURCE_DEPTH_INST_BOUNDED",SOURCE_DEPTH_INST_BOUNDED;
 "SOURCE_DEPTH_INSTANTIATE_LIST",SOURCE_DEPTH_INSTANTIATE_LIST];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT BULK VERIFIED] %s\n%!" name)source_shift_bulk_theorems;;
