(* A fitted dependent field vector supplies a literal telescope fit, so
   graded constructor membership yields application slots without assuming
   those slots as an eta premise. *)
open Con_leche;;
open Spine_model;;
open Source_telescope;;
open Source_block_shape;;
open Source_hole_spines;;
let SOURCE_FITTED_LITERAL_TELESCOPE = prove
 (`!fs S cval env phi rho xs body.
   source_spineFit S cval env phi rho fs xs ==>
   teleFit S cval env phi rho(source_mkPis fs body)xs
    (interp S cval env body phi(source_consValues xs rho))`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPINE_FIT] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SOURCE_MK_PIS;SOURCE_CONS_VALUES;SOURCE_TELEFIT_NIL_EQ];
    REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
    ASM_SIMP_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;
      SOURCE_MK_PIS;SOURCE_CONS_VALUES;SOURCE_TELEFIT_PI_EQ]]);;
let SOURCE_FITTED_TELESCOPE_SLOTS = prove
 (`!S cval env phi rho fs xs body f.
   SetTheory S /\ source_spineFit S cval env phi rho fs xs /\
   GradedDenoted S cval env(source_mkPis fs body)phi rho /\
   st_mem S f(interp S cval env(source_mkPis fs body)phi rho) ==>
   spine_slots S f xs /\
   st_mem S(spine_apps S f xs)(interp S cval env body phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SPINE_SLOTS_OF_FIT THEN
  MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`rho:num->V`;`source_mkPis fs body`] THEN
  ASM_SIMP_TAC[SOURCE_FITTED_LITERAL_TELESCOPE]);;
let source_fitted_telescope_slots_theorems=[
 "SOURCE_FITTED_LITERAL_TELESCOPE",SOURCE_FITTED_LITERAL_TELESCOPE;
 "SOURCE_FITTED_TELESCOPE_SLOTS",SOURCE_FITTED_TELESCOPE_SLOTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED TELESCOPE SLOTS VERIFIED] %s\n%!" name)source_fitted_telescope_slots_theorems;;
