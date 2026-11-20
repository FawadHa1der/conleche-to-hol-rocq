(* A finite bound over the actual stored member and constructor positions.
   Each row uses its retained normalized fields and a fixed empty tuple. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Source_recursive_finite_bounds;;
open Source_stored_group_telescope_bound;;
let SOURCE_LFP_GROUP_ROWS_BOUND = new_definition
 `source_lfpGroupRowsBound S cval env phi D psi key grp ord af fields rho=
   source_finiteBound S(source_lfpMembers D)(\m.
    source_finiteBound S(LENGTH(source_lfpFields D m))(\j.
     source_lfpGroupTelescopeBound S cval env phi D psi key grp(ord m j)(af m j)(fields m j)rho))`;;
let SOURCE_LFP_GROUP_ROWS_BOUND_SMALL = prove
 (`!S cval env phi D psi key grp ord af fields rho. SetTheory S ==>
   source_smallAt S(source_lfpLevel D psi)
    (source_lfpGroupRowsBound S cval env phi D psi key grp ord af fields rho)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_LFP_GROUP_ROWS_BOUND] THEN
  MATCH_MP_TAC SOURCE_FINITE_BOUND_SMALL THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_FINITE_BOUND_SMALL THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SOURCE_LFP_GROUP_TELESCOPE_BOUND_SMALL]);;
let SOURCE_LFP_GROUP_ROWS_BOUND_CONTAINS = prove
 (`!S cval env phi D psi key grp ord af fields rho m j.
   SetTheory S /\ m<source_lfpMembers D /\ j<LENGTH(source_lfpFields D m) ==>
   c_subset(st_core S)
    (source_lfpGroupTelescopeBound S cval env phi D psi key grp(ord m j)(af m j)(fields m j)rho)
    (source_lfpGroupRowsBound S cval env phi D psi key grp ord af fields rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_GROUP_ROWS_BOUND;c_subset;GSYM st_mem] THEN
  X_GEN_TAC `z:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[SOURCE_FINITE_BOUND_MEM] THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SOURCE_FINITE_BOUND_MEM] THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]);;
let source_stored_group_finite_bound_theorems=[
 "SOURCE_LFP_GROUP_ROWS_BOUND_SMALL",SOURCE_LFP_GROUP_ROWS_BOUND_SMALL;
 "SOURCE_LFP_GROUP_ROWS_BOUND_CONTAINS",SOURCE_LFP_GROUP_ROWS_BOUND_CONTAINS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP FINITE BOUND VERIFIED] %s\n%!" name)source_stored_group_finite_bound_theorems;;
