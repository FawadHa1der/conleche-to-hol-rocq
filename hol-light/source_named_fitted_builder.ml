(* Raw parameter fitting supplies the missing typed prefix of a named
   recorded constructor. Normalized field slots can then be appended. *)
open Con_leche;;
open Spine_model;;
open Source_block_shape;;
open Source_ctor_parameter_parts;;
open Source_recorded_ctor_assignment;;
open Source_fitted_telescope_slots;;
let SOURCE_NAMED_RECORDED_FITTED_SLOTS = prove
 (`!S cval env next out ctx iws p outs cv nf j closed phi values xs params tail.
   let psi=Level_substFn phi(cv_lparams cv)(MAP LParam(cv_lparams cv)) in
   let ctor=source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi in
   let fields=source_recordedCtorAt S cval env psi ctx(\i. st_empty S)values iws p outs j nf closed in
   SetTheory S /\ source_stripPis(source_ctxNumParams ctx)(cv_type cv)=SOME(params,tail) /\
   source_spineFit S next out psi(\i. st_empty S)params values /\
   GradedDenoted S next out(cv_type cv)psi(\i. st_empty S) /\
   st_mem S ctor(interp S next out(cv_type cv)psi(\i. st_empty S)) /\
   spine_slots S fields xs ==>
   spine_slots S ctor(APPEND values xs) /\
   spine_apps S ctor(APPEND values xs)=spine_apps S fields xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_formerParameters(source_ctxNumParams ctx)cv=params` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTOR_PARAMETER_FIELDS THEN EXISTS_TAC `tail:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_mkPis params tail=cv_type cv` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_ctxNumParams ctx`;`cv_type cv`;`params:kexpr list`;`tail:kexpr`]
      SOURCE_STRIP_PIS_REBUILD) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`next:kname->(kname->num)->V`;`out:kenv`;
    `Level_substFn phi(cv_lparams cv)(MAP LParam(cv_lparams cv))`;`\i:num. st_empty S`;
    `params:kexpr list`;`values:V list`;`tail:kexpr`;
    `source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi`]
    SOURCE_FITTED_TELESCOPE_SLOTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `spine_apps S(source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi)values=
    source_recordedCtorAt S cval env(Level_substFn phi(cv_lparams cv)(MAP LParam(cv_lparams cv)))
      ctx(\i. st_empty S)values iws p outs j nf closed` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NAMED_RECORDED_CTOR_PARAMS THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SPINE_SLOTS_APPEND;SPINE_APPS_APPEND]);;
let source_named_fitted_builder_theorems=[
 "SOURCE_NAMED_RECORDED_FITTED_SLOTS",SOURCE_NAMED_RECORDED_FITTED_SLOTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NAMED FITTED BUILDER VERIFIED] %s\n%!" name)source_named_fitted_builder_theorems;;
