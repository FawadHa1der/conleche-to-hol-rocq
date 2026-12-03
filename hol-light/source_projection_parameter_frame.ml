(* The generator's parameter variables denote the actual parameter list
   in the valuation used by stored projection bodies. *)
open Con_leche;;
open Spine_model;;
open Source_syntax;;
open Source_identity_reduction;;
open Source_defeq_body;;
open Source_block_constructors;;
open Source_hole_spines;;
open Source_bulk_prefix;;
open Source_projection_reading;;
open Source_projection_syntax;;
open Source_residual_parameter_values;;
let SOURCE_VALUE_PREFIX_APPEND = prove
 (`!xs:V list. !ys rho. source_valuePrefix(APPEND xs ys)rho=
   source_valuePrefix xs(source_valuePrefix ys rho)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;SOURCE_VALUE_PREFIX]);;
let SOURCE_VALUE_PREFIX_REVERSE = prove
 (`!xs:V list. !rho. source_valuePrefix(REVERSE xs)rho=source_consValues xs rho`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[REVERSE;SOURCE_VALUE_PREFIX_APPEND;
    SOURCE_VALUE_PREFIX;SOURCE_CONS_VALUES]);;
let SOURCE_PROJECTION_BODY_RHO_CONS = prove
 (`!ps:V list. !major rho. source_projectionBodyRho ps major rho=
   source_consValues[major](source_consValues ps rho)`,
  REWRITE_TAC[SOURCE_PROJECTION_BODY_RHO;SOURCE_VALUE_PREFIX;SOURCE_VALUE_PREFIX_REVERSE;
    SOURCE_CONS_VALUES]);;
let SOURCE_PROJECTION_BODY_RHO_MAJOR = prove
 (`!ps:V list. !major rho. source_projectionBodyRho ps major rho 0=major`,
  REWRITE_TAC[SOURCE_PROJECTION_BODY_RHO;SOURCE_VALUE_PREFIX;vpush]);;
let SOURCE_STRUCT_PROJECTION_PARAMETERS = prove
 (`!S cval env phi ps major rho np. LENGTH(ps:V list)=np ==>
   MAP(\a. interp S cval env a phi(source_projectionBodyRho ps major rho))
     (source_structProjPs np)=ps`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_structProjPs np=source_structPsAt 1 np` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_STRUCT_PROJ_PS;SOURCE_STRUCT_PS;LIST_EQ;LENGTH_MAP;LENGTH_LIST_OF_SEQ] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[EL_MAP;LENGTH_LIST_OF_SEQ;EL_LIST_OF_SEQ;I_THM;ONE;ADD_CLAUSES;SOURCE_SUB_LAST_INDEX];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`ps:V list`;`[major:V]`;`np:num`]SOURCE_STRUCT_PS_VALUES) THEN
  ASM_REWRITE_TAC[LENGTH;ONE;SOURCE_PROJECTION_BODY_RHO_CONS]);;
let SOURCE_STRUCT_PROJECTION_PARAMETERS_GRADED = prove
 (`!S cval env phi rho np.
   ALL(\a. ~source_hasFvar a /\ GradedDenoted S cval env a phi rho)(source_structProjPs np)`,
  REWRITE_TAC[SOURCE_STRUCT_PROJ_PS;ALL_MAP;o_DEF;SOURCE_HAS_FVAR_CLAUSES;GradedDenoted] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;
let source_projection_parameter_frame_theorems=[
 "SOURCE_VALUE_PREFIX_APPEND",SOURCE_VALUE_PREFIX_APPEND;
 "SOURCE_VALUE_PREFIX_REVERSE",SOURCE_VALUE_PREFIX_REVERSE;
 "SOURCE_PROJECTION_BODY_RHO_CONS",SOURCE_PROJECTION_BODY_RHO_CONS;
 "SOURCE_PROJECTION_BODY_RHO_MAJOR",SOURCE_PROJECTION_BODY_RHO_MAJOR;
 "SOURCE_STRUCT_PROJECTION_PARAMETERS",SOURCE_STRUCT_PROJECTION_PARAMETERS;
 "SOURCE_STRUCT_PROJECTION_PARAMETERS_GRADED",SOURCE_STRUCT_PROJECTION_PARAMETERS_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION PARAMETER FRAME VERIFIED] %s\n%!" name)source_projection_parameter_frame_theorems;;
