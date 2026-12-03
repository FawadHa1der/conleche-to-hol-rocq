(* The full source projection-body generator, including parameter
   instantiation, follows the actual nonpoint constructor spine. *)
open Con_leche;;
open Spine_model;;
open Source_syntax;;
open Source_nest_syntax;;
open Source_projection_syntax;;
open Source_projection_body_traversal;;
open Source_projection_parameter_traversal;;
let SOURCE_STRUCT_PROJ_BODIES_TYPED = prove
 (`!S cval env phi rho t np nf cty bodies f.
   SetTheory S /\ source_structProjBodies t np nf cty=SOME bodies /\
   ~source_hasFvar cty /\ GradedDenoted S cval env cty phi rho /\
   st_IsTy S(interp S cval env cty phi rho) /\
   st_mem S f(interp S cval env cty phi rho) /\
   ALL(\a. ~source_hasFvar a /\ GradedDenoted S cval env a phi rho)(source_structProjPs np) /\
   spine_slots S f(APPEND(MAP(\a. interp S cval env a phi rho)(source_structProjPs np))
     (source_projectionSpineValues S 0 nf(rho 0))) /\
   ~(spine_apps S f(APPEND(MAP(\a. interp S cval env a phi rho)(source_structProjPs np))
     (source_projectionSpineValues S 0 nf(rho 0)))=st_pt S) /\
   (!j. j<nf ==> ?entry. Env_findProj env t j=SOME entry) ==>
   ALL2(\body field. GradedDenoted S cval env body phi rho /\
     st_IsTy S(interp S cval env body phi rho) /\
     st_mem S field(interp S cval env body phi rho))
    bodies(source_projectionSpineValues S 0 nf(rho 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?mid. source_instPisAtLift(source_structProjPs np)cty=SOME mid /\
    source_structProjBodiesGo t nf 0 mid=SOME bodies`
    (X_CHOOSE_THEN `mid:kexpr` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_STRUCT_PROJ_BODIES;SOURCE_OPTION_BIND_SOME];ALL_TAC] THEN
  MP_TAC(SPECL[`source_structProjPs np`;`cty:kexpr`;`mid:kexpr`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`f:V`;
    `source_projectionSpineValues S 0 nf(rho 0)`]SOURCE_INST_PIS_AT_LIFT_TYPED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`nf:num`;`t:kname`;`0`;`mid:kexpr`;`bodies:kexpr list`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `spine_apps S f(MAP(\a. interp S cval env a phi rho)(source_structProjPs np))`]
    SOURCE_PROJ_BODIES_GO_TYPED) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES]);;
let source_projection_telescope_theorems=[
 "SOURCE_STRUCT_PROJ_BODIES_TYPED",SOURCE_STRUCT_PROJ_BODIES_TYPED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION TELESCOPE VERIFIED] %s\n%!" name)source_projection_telescope_theorems;;
