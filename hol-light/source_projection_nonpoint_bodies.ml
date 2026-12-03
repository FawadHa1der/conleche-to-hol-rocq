(* Select the actual generated field body in the stored projection frame.
   The nonpoint constructor spine remains to be supplied by its carrier case. *)
open Con_leche;;
open Spine_model;;
open Source_syntax;;
open Source_nest_context;;
open Source_constructor_indices;;
open Source_projection_syntax;;
open Source_projection_body_traversal;;
open Source_projection_reading;;
open Source_projection_telescope;;
open Source_projection_parameter_frame;;
let SOURCE_PROJECTION_SPINE_VALUES_LENGTH = prove
 (`!n S i major. LENGTH(source_projectionSpineValues S i n major)=n`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_PROJECTION_SPINE_VALUES;LENGTH]);;
let SOURCE_PROJECTION_SPINE_VALUES_EL = prove
 (`!n S i major j. j<n ==>
   EL j(source_projectionSpineValues S i n major)=st_field S(SUC(i+j))major`,
  INDUCT_TAC THENL [REWRITE_TAC[LT];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "projection_index_ih") THEN
  MAP_EVERY X_GEN_TAC[`S:st_ops`;`i:num`;`major:V`] THEN INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_PROJECTION_SPINE_VALUES;EL;HD;ADD_CLAUSES];
    REWRITE_TAC[LT_SUC;SOURCE_PROJECTION_SPINE_VALUES;EL;TL;ADD_CLAUSES] THEN DISCH_TAC THEN
    USE_THEN "projection_index_ih" (fun th -> MATCH_MP_TAC(REWRITE_RULE[ADD_CLAUSES]
      (SPECL[`S:st_ops`;`SUC i`;`major:V`;`j:num`]th))) THEN ASM_REWRITE_TAC[]]);;
let SOURCE_STRUCT_PROJECTION_NONPOINT_BODIES = prove
 (`!S cval env phi rho t np nf cty bodies f ps major.
   SetTheory S /\ source_structProjBodies t np nf cty=SOME bodies /\ LENGTH ps=np /\
   ~source_hasFvar cty /\
   GradedDenoted S cval env cty phi(source_projectionBodyRho ps major rho) /\
   st_IsTy S(interp S cval env cty phi(source_projectionBodyRho ps major rho)) /\
   st_mem S f(interp S cval env cty phi(source_projectionBodyRho ps major rho)) /\
   spine_slots S f(APPEND ps(source_projectionSpineValues S 0 nf major)) /\
   ~(spine_apps S f(APPEND ps(source_projectionSpineValues S 0 nf major))=st_pt S) /\
   (!j. j<nf ==> ?entry. Env_findProj env t j=SOME entry) ==>
   ALL2(\body field. GradedDenoted S cval env body phi(source_projectionBodyRho ps major rho) /\
     st_IsTy S(interp S cval env body phi(source_projectionBodyRho ps major rho)) /\
     st_mem S field(interp S cval env body phi(source_projectionBodyRho ps major rho)))
    bodies(source_projectionSpineValues S 0 nf major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `source_projectionBodyRho(ps:V list)(major:V)(rho:num->V)`;`t:kname`;`np:num`;`nf:num`;
    `cty:kexpr`;`bodies:kexpr list`;`f:V`]SOURCE_STRUCT_PROJ_BODIES_TYPED) THEN
  ASM_SIMP_TAC[SOURCE_STRUCT_PROJECTION_PARAMETERS;SOURCE_STRUCT_PROJECTION_PARAMETERS_GRADED;
    SOURCE_PROJECTION_BODY_RHO_MAJOR]);;
let SOURCE_PROJECTION_BODIES_SELECT = prove
 (`!S cval env phi rho t np nf cty bodies major i.
   source_structProjBodies t np nf cty=SOME bodies /\ i<nf /\
   ALL2(\body field. GradedDenoted S cval env body phi rho /\
     st_IsTy S(interp S cval env body phi rho) /\
     st_mem S field(interp S cval env body phi rho))
    bodies(source_projectionSpineValues S 0 nf major) ==>
   GradedDenoted S cval env(source_getDefault bodies i(EBVar 0))phi rho /\
   st_IsTy S(interp S cval env(source_getDefault bodies i(EBVar 0))phi rho) /\
   st_mem S(st_field S(SUC i)major)
    (interp S cval env(source_getDefault bodies i(EBVar 0))phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(bodies:kexpr list)=nf` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PROJ_BODIES_LENGTH];ALL_TAC] THEN
  MP_TAC(ISPECL[`bodies:kexpr list`;`source_projectionSpineValues S 0 nf major`;
    `\body field. GradedDenoted S cval env body phi rho /\
      st_IsTy S(interp S cval env body phi rho) /\
      st_mem S field(interp S cval env body phi rho)`;`i:num`]SOURCE_ALL2_AT) THEN
  ASM_SIMP_TAC[SOURCE_PROJECTION_SPINE_VALUES_EL;SOURCE_PROJECTION_SPINE_VALUES_LENGTH;
    SOURCE_GET_DEFAULT;ADD_CLAUSES]);;
let source_projection_nonpoint_bodies_theorems=[
 "SOURCE_PROJECTION_SPINE_VALUES_LENGTH",SOURCE_PROJECTION_SPINE_VALUES_LENGTH;
 "SOURCE_PROJECTION_SPINE_VALUES_EL",SOURCE_PROJECTION_SPINE_VALUES_EL;
 "SOURCE_STRUCT_PROJECTION_NONPOINT_BODIES",SOURCE_STRUCT_PROJECTION_NONPOINT_BODIES;
 "SOURCE_PROJECTION_BODIES_SELECT",SOURCE_PROJECTION_BODIES_SELECT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION NONPOINT BODIES VERIFIED] %s\n%!" name)source_projection_nonpoint_bodies_theorems;;
