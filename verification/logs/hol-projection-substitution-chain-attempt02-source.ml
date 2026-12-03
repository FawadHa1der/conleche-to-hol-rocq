(* Capture-avoiding substitution of the actual projection arguments agrees
   with pushing their values even when those values are not typed fields. *)
open Con_leche;;
open Spine_model;;
open Source_defeq_body;;
open Source_hole_spines;;
open Source_projection_syntax;;
open Source_projection_lift_scope;;
open Source_projection_lift_reading;;
open Source_result_parameter_values;;
let SOURCE_PROJECTION_ARGS_LIFT = new_recursive_definition list_RECURSION
 `(!depth e. source_projectionArgsLift [] depth e=e) /\
  (!a args depth e. source_projectionArgsLift(CONS a args)depth e=
   source_projectionArgsLift args depth(source_instantiate1Lift e a(LENGTH args+depth)))`;;
let SOURCE_PROJECTION_ARGS_LIFT_NO_FVAR = prove
 (`!args depth e. ALL(\a. ~source_hasFvar a)args /\ ~source_hasFvar e ==>
   ~source_hasFvar(source_projectionArgsLift args depth e)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_PROJECTION_ARGS_LIFT;ALL] THEN
  ASM_MESON_TAC[SOURCE_INSTANTIATE1_LIFT_CLOSED_FVARS]);;
let SOURCE_PROJECTION_ARGS_LIFT_FORALL = prove
 (`!args depth dom body. source_projectionArgsLift args depth(EForall dom body)=
   EForall(source_projectionArgsLift args depth dom)(source_projectionArgsLift args(SUC depth)body)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_PROJECTION_ARGS_LIFT;
    SOURCE_INSTANTIATE1_LIFT;ADD_CLAUSES]);;
let projection_chain_debug name : tactic = fun goal -> print_endline name; print_goal goal; ALL_TAC goal;;
let SOURCE_PROJECTION_ARGS_LIFT_READING = prove
 (`!args e S cval env phi rho xs.
   ~source_hasFvar e /\ ALL(\a. ~source_hasFvar a /\ GradedDenoted S cval env a phi rho)args ==>
   interp S cval env(source_projectionArgsLift args(LENGTH xs)e)phi(source_consValues xs rho)=
    interp S cval env e phi(source_consValues xs
      (source_consValues(MAP(\a. interp S cval env a phi rho)args)rho)) /\
   (GradedDenoted S cval env(source_projectionArgsLift args(LENGTH xs)e)phi(source_consValues xs rho) <=>
    GradedDenoted S cval env e phi(source_consValues xs
      (source_consValues(MAP(\a. interp S cval env a phi rho)args)rho)))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_PROJECTION_ARGS_LIFT;MAP;SOURCE_CONS_VALUES];ALL_TAC] THEN
  projection_chain_debug "CHAIN_AFTER_INDUCTION" THEN
  POP_ASSUM(LABEL_TAC "projection_chain_ih") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN projection_chain_debug "CHAIN_INPUTS" THEN
  SUBGOAL_THEN `~source_hasFvar(source_instantiate1Lift e h(LENGTH(t:kexpr list)+LENGTH(xs:V list)))`
   ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INSTANTIATE1_LIFT_CLOSED_FVARS THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  projection_chain_debug "CHAIN_BEFORE_IH" THEN
  USE_THEN "projection_chain_ih" (MP_TAC o SPECL[
    `source_instantiate1Lift e h(LENGTH(t:kexpr list)+LENGTH(xs:V list))`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]) THEN
  ASM_REWRITE_TAC[] THEN projection_chain_debug "CHAIN_IH_ANTECEDENT" THEN STRIP_TAC THEN projection_chain_debug "CHAIN_IH_FACTS" THEN
  REWRITE_TAC[SOURCE_PROJECTION_ARGS_LIFT;MAP;SOURCE_CONS_VALUES] THEN ASM_REWRITE_TAC[] THEN projection_chain_debug "CHAIN_NORMALIZED" THEN
  SUBGOAL_THEN `shiftE(LENGTH(t:kexpr list)+LENGTH(xs:V list))0
    (source_consValues xs(source_consValues(MAP(\a. interp S cval env a phi rho)t)rho))=rho`
    ASSUME_TAC THENL
   [MP_TAC(SPECL[`MAP(\a. interp S cval env a phi rho)(t:kexpr list)`;`xs:V list`;`rho:num->V`]
      SOURCE_SHIFT_PARAMETER_FIELDS) THEN REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `instE(interp S cval env h phi rho)(LENGTH(t:kexpr list)+LENGTH(xs:V list))
    (source_consValues xs(source_consValues(MAP(\a. interp S cval env a phi rho)t)rho))=
    source_consValues xs(source_consValues(MAP(\a. interp S cval env a phi rho)t)
      (vpush(interp S cval env h phi rho)rho))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`MAP(\a. interp S cval env a phi rho)(t:kexpr list)`;`xs:V list`;
      `interp S cval env h phi rho`;`rho:num->V`]SOURCE_INSERT_PARAMETER_FIELDS) THEN
    REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  projection_chain_debug "CHAIN_FINAL" THEN ASM_SIMP_TAC[SOURCE_INSTANTIATE1_LIFT_READING;SOURCE_INSTANTIATE1_LIFT_GRADING]);;
let source_projection_substitution_chain_theorems=[
 "SOURCE_PROJECTION_ARGS_LIFT_NO_FVAR",SOURCE_PROJECTION_ARGS_LIFT_NO_FVAR;
 "SOURCE_PROJECTION_ARGS_LIFT_FORALL",SOURCE_PROJECTION_ARGS_LIFT_FORALL;
 "SOURCE_PROJECTION_ARGS_LIFT_READING",SOURCE_PROJECTION_ARGS_LIFT_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION SUBSTITUTION CHAIN VERIFIED] %s\n%!" name)source_projection_substitution_chain_theorems;;
