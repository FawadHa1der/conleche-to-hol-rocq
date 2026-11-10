(* The actual mutual checker now obtains both projection inference callbacks
   from static table scopes and field value laws. Reduction, structure eta,
   and table construction obligations remain explicit. *)
open Con_leche;;
open Source_value_scope;;
open Source_nat_invariant;;
open Source_nat_wf_invariant;;
open Source_semantic_services;;
open Source_knot_sound;;
open Source_native_certified_knot;;
open Source_projection_frames;;
open Source_projection_types;;
open Source_projection_inference;;
let SOURCE_TABLE_CERTIFIED_SERVICES = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   source_natCertified S cval env /\ source_wfCertified S cval env /\
   (natLit_wf env ==> source_natLitSupported env) /\
   source_projectionScoped env /\ source_projectionTypes S cval env ==>
   source_certifiedEnvServices S cval env phi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CERTIFIED_ENV_SERVICES] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC SOURCE_PROJECTION_FULL THEN MAP_EVERY EXISTS_TAC[`ty:kexpr`;`ty':kexpr`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_PROJECTION_IO THEN MAP_EVERY EXISTS_TAC[`ty:kexpr`;`ty':kexpr`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_TABLE_CERTIFIED_KNOT = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   source_natCertified S cval env /\ source_wfCertified S cval env /\
   (natLit_wf env ==> source_natLitSupported env) /\ source_projectionScoped env /\
   source_projectionTypes S cval env /\ source_hereditaryServices S cval env phi ==>
   !fuel mode. source_verifiedChecks mode ==> source_callsSound S cval env phi(source_pureKnot mode fuel)`,
  MESON_TAC[SOURCE_TABLE_CERTIFIED_SERVICES;SOURCE_NATIVE_CERTIFIED_KNOT]);;
let SOURCE_TABLE_CERTIFIED_CORE = prove
 (`!S cval env phi mode. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   source_natCertified S cval env /\ source_wfCertified S cval env /\
   (natLit_wf env ==> source_natLitSupported env) /\ source_projectionScoped env /\
   source_projectionTypes S cval env /\ source_hereditaryServices S cval env phi /\ source_verifiedChecks mode ==>
   source_callsSound S cval env phi(source_core mode)`,
  MESON_TAC[SOURCE_TABLE_CERTIFIED_SERVICES;SOURCE_NATIVE_CERTIFIED_CORE]);;
let source_projection_services_theorems = [
 "SOURCE_TABLE_CERTIFIED_SERVICES",SOURCE_TABLE_CERTIFIED_SERVICES;
 "SOURCE_TABLE_CERTIFIED_KNOT",SOURCE_TABLE_CERTIFIED_KNOT;
 "SOURCE_TABLE_CERTIFIED_CORE",SOURCE_TABLE_CERTIFIED_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTION SERVICES VERIFIED] %s\n%!" name)source_projection_services_theorems;;
