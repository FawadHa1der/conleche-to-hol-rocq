(* Named constructor assignments curry the actual raw parameter domains,
   then the original normalized field domains, at the declared valuation. *)
open Con_leche;;
open Source_ctor_parameter_parts;;
open Source_projected_values;;
open Source_recorded_ctor_type;;
let SOURCE_RECORDED_CTOR_AT = new_definition
 `source_recordedCtorAt S cval env phi ctx rho values iws p outs j nf closed=
   source_holeFamily S cval env phi(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)
    (source_readCtorFields(source_hiAt ctx 0)nf closed)(\xs. source_injection S(Level_eval phi(source_ctxSort ctx))j xs)`;;
let SOURCE_NAMED_RECORDED_CTOR = new_definition
 `source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi=
   let psi=Level_substFn phi(cv_lparams cv)(MAP LParam(cv_lparams cv)) in
   source_holeFamily S next out psi(\i. st_empty S)(source_formerParameters(source_ctxNumParams ctx)cv)
    (\values. source_recordedCtorAt S cval env psi ctx(\i. st_empty S)values iws p outs j nf closed)`;;
let SOURCE_RECORDED_CTOR_AT_APP = prove
 (`!S cval env phi ctx rho values iws p outs j nf closed xs.
   SetTheory S /\ source_spineFit S cval env phi(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs)
    (source_readCtorFields(source_hiAt ctx 0)nf closed)xs ==>
   spine_apps S(source_recordedCtorAt S cval env phi ctx rho values iws p outs j nf closed)xs=
    source_injection S(Level_eval phi(source_ctxSort ctx))j xs`,
  REWRITE_TAC[SOURCE_RECORDED_CTOR_AT] THEN SIMP_TAC[SOURCE_HOLE_FAMILY_APP]);;
let SOURCE_NAMED_RECORDED_CTOR_PARAMS = prove
 (`!S cval env next out ctx iws p outs cv nf j closed phi values.
   SetTheory S /\ source_spineFit S next out(Level_substFn phi(cv_lparams cv)(MAP LParam(cv_lparams cv)))(\i. st_empty S)
    (source_formerParameters(source_ctxNumParams ctx)cv)values ==>
   spine_apps S(source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi)values=
    source_recordedCtorAt S cval env(Level_substFn phi(cv_lparams cv)(MAP LParam(cv_lparams cv)))ctx(\i. st_empty S)values iws p outs j nf closed`,
  REWRITE_TAC[SOURCE_NAMED_RECORDED_CTOR;LET_DEF;LET_END_DEF] THEN SIMP_TAC[SOURCE_HOLE_FAMILY_APP]);;
let SOURCE_NAMED_RECORDED_CTOR_MEMBER = prove
 (`!S cval env next out ctx iws p outs cv nf j closed phi fs rest rho.
   SetTheory S /\ source_closedWithParams(cv_lparams cv)(cv_type cv) /\
   source_stripPis(source_ctxNumParams ctx)(cv_type cv)=SOME(fs,rest) /\
   GradedDenoted S next out(cv_type cv)(Level_substFn phi(cv_lparams cv)(MAP LParam(cv_lparams cv)))(\i. st_empty S) /\
   (!values. source_spineFit S next out(Level_substFn phi(cv_lparams cv)(MAP LParam(cv_lparams cv)))(\i. st_empty S)fs values ==>
    st_mem S(source_recordedCtorAt S cval env(Level_substFn phi(cv_lparams cv)(MAP LParam(cv_lparams cv)))ctx(\i. st_empty S)values iws p outs j nf closed)
      (interp S next out rest(Level_substFn phi(cv_lparams cv)(MAP LParam(cv_lparams cv)))(source_consValues values(\i. st_empty S)))) ==>
   st_mem S(source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi)(interp S next out(cv_type cv)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_formerParameters(source_ctxNumParams ctx)cv=fs` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTOR_PARAMETER_FIELDS];ALL_TAC] THEN
  SUBGOAL_THEN `interp S next out(cv_type cv)phi rho=
    interp S next out(cv_type cv)(Level_substFn phi(cv_lparams cv)(MAP LParam(cv_lparams cv)))(\i. st_empty S)` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLOSED_READING;SOURCE_INTERP_RESTRICT_SELF;SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  SUBGOAL_THEN `source_mkPis fs rest=cv_type cv` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRIP_PIS_REBUILD];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_NAMED_RECORDED_CTOR;LET_DEF;LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis fs rest=cv_type cv`)] THEN
  MATCH_MP_TAC SOURCE_HOLE_FAMILY_TYPE_MEMBER THEN ASM_REWRITE_TAC[]);;
let source_recorded_ctor_assignment_theorems=[
 "SOURCE_RECORDED_CTOR_AT_APP",SOURCE_RECORDED_CTOR_AT_APP;
 "SOURCE_NAMED_RECORDED_CTOR_PARAMS",SOURCE_NAMED_RECORDED_CTOR_PARAMS;
 "SOURCE_NAMED_RECORDED_CTOR_MEMBER",SOURCE_NAMED_RECORDED_CTOR_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECORDED CTOR ASSIGNMENT VERIFIED] %s\n%!" name)source_recorded_ctor_assignment_theorems;;
