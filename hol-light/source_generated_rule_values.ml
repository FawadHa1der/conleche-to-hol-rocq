(* Interpretation and application of generated lambda telescopes use the
   actual dependent domains, not a separately supplied rule evaluator. *)
open Con_leche;;
open Source_generated_lambdas;;
open Source_hole_values;;
let SOURCE_MK_LAMS_READING = prove
 (`!fs S cval env phi rho body.
   interp S cval env(source_mkLams fs body)phi rho=
    source_holeFamily S cval env phi rho fs
     (\xs. interp S cval env body phi(source_consValues xs rho))`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_MK_LAMS;SOURCE_HOLE_FAMILY;SOURCE_CONS_VALUES;interp]);;
let SOURCE_GENERATED_LAMS_READING = prove
 (`!fs d body S cval env phi rho.
   source_rawFieldFrames d fs /\ source_frame(d+LENGTH fs)body ==>
   interp S cval env(source_readAt d(source_closeLams fs d body))phi rho=
    source_holeFamily S cval env phi rho(source_readFields d fs)
     (\xs. interp S cval env(source_readAt(d+LENGTH fs)body)phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_READ_CLOSE_LAMS;SOURCE_MK_LAMS_READING]);;
let SOURCE_GENERATED_LAMS_APPLY = prove
 (`!fs d body S cval env phi rho values.
   SetTheory S /\ source_rawFieldFrames d fs /\ source_frame(d+LENGTH fs)body /\
   source_spineFit S cval env phi rho(source_readFields d fs)values ==>
   spine_apps S(interp S cval env(source_readAt d(source_closeLams fs d body))phi rho)values=
    interp S cval env(source_readAt(d+LENGTH fs)body)phi(source_consValues values rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_GENERATED_LAMS_READING;SOURCE_HOLE_FAMILY_APP]);;
let SOURCE_GENERATED_LAMS_MEMBER = prove
 (`!fs d body result S cval env phi rho.
   SetTheory S /\ source_rawFieldFrames d fs /\ source_frame(d+LENGTH fs)body /\
   GradedDenoted S cval env(source_mkPis(source_readFields d fs)result)phi rho /\
   (!values. source_spineFit S cval env phi rho(source_readFields d fs)values ==>
    st_mem S(interp S cval env(source_readAt(d+LENGTH fs)body)phi(source_consValues values rho))
     (interp S cval env result phi(source_consValues values rho))) ==>
   st_mem S(interp S cval env(source_readAt d(source_closeLams fs d body))phi rho)
    (interp S cval env(source_mkPis(source_readFields d fs)result)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_GENERATED_LAMS_READING] THEN
  MATCH_MP_TAC SOURCE_HOLE_FAMILY_TYPE_MEMBER THEN ASM_REWRITE_TAC[]);;
let source_generated_rule_values_theorems=[
 "SOURCE_MK_LAMS_READING",SOURCE_MK_LAMS_READING;
 "SOURCE_GENERATED_LAMS_READING",SOURCE_GENERATED_LAMS_READING;
 "SOURCE_GENERATED_LAMS_APPLY",SOURCE_GENERATED_LAMS_APPLY;
 "SOURCE_GENERATED_LAMS_MEMBER",SOURCE_GENERATED_LAMS_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE GENERATED RULE VALUES VERIFIED] %s\n%!" name)source_generated_rule_values_theorems;;
