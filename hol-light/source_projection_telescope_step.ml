(* Exact typed steps of the projection-body generator. The source's lifted
   substitution is used at every step; field arguments are actual EProj terms. *)
open Con_leche;;
open Spine_model;;
open Graded_context;;
open Source_defeq_body;;
open Source_projection_syntax;;
open Source_projection_lift_scope;;
open Source_projection_lift_reading;;
let SOURCE_PROJECTION_SUBSTITUTED_TYPE = prove
 (`!S cval env phi rho dom body value.
   ~source_hasFvar body /\ ~source_hasFvar value /\
   GradedDenoted S cval env(EForall dom body)phi rho /\
   GradedDenoted S cval env value phi rho /\
   st_mem S(interp S cval env value phi rho)(interp S cval env dom phi rho) ==>
   ~source_hasFvar(source_instantiate1Lift body value 0) /\
   GradedDenoted S cval env(source_instantiate1Lift body value 0)phi rho /\
   st_IsTy S(interp S cval env(source_instantiate1Lift body value 0)phi rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GradedDenoted] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_INSTANTIATE1_LIFT_CLOSED_FVARS];
    ASM_SIMP_TAC[SOURCE_INSTANTIATE1_LIFT_GRADING;SOURCE_INSTANTIATE1_LIFT_READING;
      SHIFTE_ZERO_FUN;INSTE_ZERO_FUN] THEN ASM_MESON_TAC[]]);;
let SOURCE_PROJECTION_TYPED_SPINE_STEP = prove
 (`!S cval env phi rho dom body value f xs.
   SetTheory S /\ ~source_hasFvar body /\ ~source_hasFvar value /\
   GradedDenoted S cval env(EForall dom body)phi rho /\
   GradedDenoted S cval env value phi rho /\
   st_mem S f(interp S cval env(EForall dom body)phi rho) /\
   spine_slots S f(CONS(interp S cval env value phi rho)xs) /\
   ~(spine_apps S f(CONS(interp S cval env value phi rho)xs)=st_pt S) ==>
   st_mem S(interp S cval env value phi rho)(interp S cval env dom phi rho) /\
   ~source_hasFvar(source_instantiate1Lift body value 0) /\
   GradedDenoted S cval env(source_instantiate1Lift body value 0)phi rho /\
   st_IsTy S(interp S cval env(source_instantiate1Lift body value 0)phi rho) /\
   st_mem S(st_app S f(interp S cval env value phi rho))
     (interp S cval env(source_instantiate1Lift body value 0)phi rho) /\
   spine_slots S(st_app S f(interp S cval env value phi rho))xs /\
   ~(spine_apps S(st_app S f(interp S cval env value phi rho))xs=st_pt S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`f:V`;`interp S cval env value phi rho`;`xs:V list`;
    `interp S cval env dom phi rho`;`\x:V. interp S cval env body phi(vpush x rho)`]
    SPINE_SLOTS_TYPED_CONS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `st_mem S f(interp S cval env(EForall dom body)phi rho)` THEN
    REWRITE_TAC[interp];ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`dom:kexpr`;`body:kexpr`;`value:kexpr`]SOURCE_PROJECTION_SUBSTITUTED_TYPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC BETA_RULE THEN
  ASM_SIMP_TAC[SOURCE_INSTANTIATE1_LIFT_READING;SHIFTE_ZERO_FUN;INSTE_ZERO_FUN]);;
let SOURCE_STRUCT_PROJECTION_ARGUMENT = prove
 (`!S cval env phi rho t i.
   (?entry. Env_findProj env t i=SOME entry) ==>
   ~source_hasFvar(source_structProjArgP t i) /\
   GradedDenoted S cval env(source_structProjArgP t i)phi rho /\
   interp S cval env(source_structProjArgP t i)phi rho=st_field S(SUC i)(rho 0)`,
  REWRITE_TAC[SOURCE_STRUCT_PROJ_ARG;SOURCE_HAS_FVAR_CLAUSES;GradedDenoted;interp] THEN
  MESON_TAC[]);;
let source_projection_telescope_step_theorems=[
 "SOURCE_PROJECTION_SUBSTITUTED_TYPE",SOURCE_PROJECTION_SUBSTITUTED_TYPE;
 "SOURCE_PROJECTION_TYPED_SPINE_STEP",SOURCE_PROJECTION_TYPED_SPINE_STEP;
 "SOURCE_STRUCT_PROJECTION_ARGUMENT",SOURCE_STRUCT_PROJECTION_ARGUMENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION TELESCOPE STEP VERIFIED] %s\n%!" name)source_projection_telescope_step_theorems;;
