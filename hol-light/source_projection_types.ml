(* Static value-level obligations for installed field tables. Actual accepted
   structure models must establish this invariant at table insertion. *)
open Con_leche;;
open Spine_model;;
open Source_inference;;
open Source_projection_reading;;
let SOURCE_PROJECTION_HEAD = new_definition
 `source_projectionHead S cval env phi n us=interp S cval env(EConst n us)phi(\i. st_pt S)`;;
let SOURCE_PROJECTION_TYPES = new_definition
 `source_projectionTypes S cval env <=> !sn i entry. Env_findProj env sn i=SOME entry ==>
   !phi us ps major rho. LENGTH us=LENGTH(source_pe_levelparams entry) /\ LENGTH ps=source_pe_numparams entry /\
   source_entryFireOk entry us /\ spine_slots S(source_projectionHead S cval env phi sn us)ps /\
   st_IsTy S(spine_apps S(source_projectionHead S cval env phi sn us)ps) /\
   st_mem S major(spine_apps S(source_projectionHead S cval env phi sn us)ps) ==>
   GradedDenoted S cval env(source_projectionBody entry us)phi(source_projectionBodyRho ps major rho) /\
   st_IsTy S(interp S cval env(source_projectionBody entry us)phi(source_projectionBodyRho ps major rho)) /\
   st_mem S(st_field S(SUC i)major)
    (interp S cval env(source_projectionBody entry us)phi(source_projectionBodyRho ps major rho))`;;
let SOURCE_PROJECTION_HEAD_RHO = prove
 (`!S cval env phi rho n us. interp S cval env(EConst n us)phi rho=source_projectionHead S cval env phi n us`,
  REWRITE_TAC[SOURCE_PROJECTION_HEAD;interp]);;
let SOURCE_PROJECTION_TYPES_EMPTY = prove
 (`!S cval. source_projectionTypes S cval Env_empty`,
  REWRITE_TAC[SOURCE_PROJECTION_TYPES;ENV_EMPTY;ENV_FINDPROJ;env_tables;find_proj;distinctness "option"]);;
let source_projection_types_theorems = [
 "SOURCE_PROJECTION_HEAD_RHO",SOURCE_PROJECTION_HEAD_RHO;
 "SOURCE_PROJECTION_TYPES_EMPTY",SOURCE_PROJECTION_TYPES_EMPTY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTION TYPES VERIFIED] %s\n%!" name)source_projection_types_theorems;;
