(* The actual lifted parameter-instantiation loop preserves the typed
   remaining constructor telescope and its unconsumed nonpoint spine. *)
open Con_leche;;
open Spine_model;;
open Source_syntax;;
open Source_defeq_body;;
open Source_projection_syntax;;
open Source_projection_telescope_step;;
let SOURCE_INST_PIS_AT_LIFT_STEP = prove
 (`!a args e out. source_instPisAtLift(CONS a args)e=SOME out <=>
   ?dom body. e=EForall dom body /\
    source_instPisAtLift args(source_instantiate1Lift body a 0)=SOME out`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST_PIS_AT_LIFT;distinctness "kexpr";injectivity "kexpr";
    distinctness "option"] THEN MESON_TAC[]);;
let SOURCE_INST_PIS_AT_LIFT_TYPED = prove
 (`!args e out S cval env phi rho f rest.
   SetTheory S /\ source_instPisAtLift args e=SOME out /\ ~source_hasFvar e /\
   ALL(\a. ~source_hasFvar a /\ GradedDenoted S cval env a phi rho)args /\
   GradedDenoted S cval env e phi rho /\ st_IsTy S(interp S cval env e phi rho) /\
   st_mem S f(interp S cval env e phi rho) /\
   spine_slots S f(APPEND(MAP(\a. interp S cval env a phi rho)args)rest) /\
   ~(spine_apps S f(APPEND(MAP(\a. interp S cval env a phi rho)args)rest)=st_pt S) ==>
   ~source_hasFvar out /\ GradedDenoted S cval env out phi rho /\
   st_IsTy S(interp S cval env out phi rho) /\
   st_mem S(spine_apps S f(MAP(\a. interp S cval env a phi rho)args))(interp S cval env out phi rho) /\
   spine_slots S(spine_apps S f(MAP(\a. interp S cval env a phi rho)args))rest /\
   ~(spine_apps S(spine_apps S f(MAP(\a. interp S cval env a phi rho)args))rest=st_pt S)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INST_PIS_AT_LIFT;injectivity "option";ALL;MAP;APPEND;spine_apps] THEN
    STRIP_TAC THEN UNDISCH_TAC `(e:kexpr)=out` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    POP_ASSUM(LABEL_TAC "parameter_ih") THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;MAP;APPEND;spine_apps] THEN STRIP_TAC THEN
    SUBGOAL_THEN `?dom body. e=EForall dom body /\
      source_instPisAtLift t(source_instantiate1Lift body h 0)=SOME out`
      (X_CHOOSE_THEN `dom:kexpr`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC)) THENL
     [ASM_MESON_TAC[SOURCE_INST_PIS_AT_LIFT_STEP];ALL_TAC] THEN
    SUBGOAL_THEN `~source_hasFvar body` ASSUME_TAC THENL
     [UNDISCH_TAC `~source_hasFvar e` THEN ASM_REWRITE_TAC[SOURCE_HAS_FVAR_CLAUSES] THEN MESON_TAC[];ALL_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `rho:num->V`;`dom:kexpr`;`body:kexpr`;`h:kexpr`;`f:V`;
      `APPEND(MAP(\a. interp S cval env a phi rho)(t:kexpr list))rest`]
      SOURCE_PROJECTION_TYPED_SPINE_STEP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[spine_apps] THEN ASM_MESON_TAC[];ALL_TAC] THEN
    STRIP_TAC THEN
    USE_THEN "parameter_ih" (fun th->MATCH_MP_TAC(SPECL[
      `source_instantiate1Lift body h 0`;`out:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;
      `env:kenv`;`phi:kname->num`;`rho:num->V`;`st_app S f(interp S cval env h phi rho)`;`rest:V list`]th)) THEN
    ASM_REWRITE_TAC[]]);;
let source_projection_parameter_traversal_theorems=[
 "SOURCE_INST_PIS_AT_LIFT_STEP",SOURCE_INST_PIS_AT_LIFT_STEP;
 "SOURCE_INST_PIS_AT_LIFT_TYPED",SOURCE_INST_PIS_AT_LIFT_TYPED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION PARAMETER TRAVERSAL VERIFIED] %s\n%!" name)source_projection_parameter_traversal_theorems;;
