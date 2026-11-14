(* One bound for every member and constructor of the exact stored field
   table. The union is finite and independent of all candidate carriers. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Source_block_telescope;;
open Source_nest_context;;
open Source_recursive_finite_bounds;;
open Source_recursive_tuple_support;;
let SOURCE_RECURSIVE_OPERATOR_BOUND = new_definition
 `source_recursiveOperatorBound S cval env phi params w k ids iws indices fields ord af =
   source_finiteBound S k(\m. source_finiteBound S(LENGTH(fields m))(\j.
    source_candidateBound S cval env phi params w k ids iws indices
      (source_getDefault(fields m)j[]) (ord m j)(af m j)))`;;
let SOURCE_RECURSIVE_OPERATOR_BOUND_SMALL = prove
 (`!S cval env phi params w k ids iws indices fields ord af. SetTheory S ==>
   source_smallAt S w(source_recursiveOperatorBound S cval env phi params w k ids iws indices fields ord af)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_RECURSIVE_OPERATOR_BOUND] THEN
  MATCH_MP_TAC SOURCE_FINITE_BOUND_SMALL THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_FINITE_BOUND_SMALL THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SOURCE_CANDIDATE_BOUND_SMALL]);;
let SOURCE_RECURSIVE_OPERATOR_BOUND_CONTAINS = prove
 (`!S cval env phi params w k ids iws indices fields ord af m j fs. SetTheory S /\ m<k /\
   source_nthOption(fields m)j=SOME fs ==>
   c_subset(st_core S)(source_candidateBound S cval env phi params w k ids iws indices fs(ord m j)(af m j))
     (source_recursiveOperatorBound S cval env phi params w k ids iws indices fields ord af)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_RECURSIVE_OPERATOR_BOUND;c_subset;GSYM st_mem] THEN
  X_GEN_TAC `b:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[SOURCE_FINITE_BOUND_MEM] THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SOURCE_FINITE_BOUND_MEM] THEN
  EXISTS_TAC `j:num` THEN ASM_SIMP_TAC[SOURCE_GET_DEFAULT]);;
let source_recursive_operator_bound_theorems = [
 "SOURCE_RECURSIVE_OPERATOR_BOUND_SMALL",SOURCE_RECURSIVE_OPERATOR_BOUND_SMALL;
 "SOURCE_RECURSIVE_OPERATOR_BOUND_CONTAINS",SOURCE_RECURSIVE_OPERATOR_BOUND_CONTAINS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE OPERATOR BOUND VERIFIED] %s\n%!" name)source_recursive_operator_bound_theorems;;
