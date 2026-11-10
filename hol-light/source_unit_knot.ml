(* The actual hereditary knot derives projection and unitlike services from
   static value laws. General iota and structure eta remain explicit here. *)
open Con_leche;;
open Source_semantic_services;;
open Source_knot_sound;;
open Source_projection_recursive;;
open Source_unit_types;;
open Source_unit_certificate;;
let SOURCE_UNIT_HEREDITARY = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\
   source_projectionFields S cval env /\ source_unitTypes S cval env /\
   (!fuel mode. source_verifiedChecks mode /\
    (!k mode'. k<=fuel /\ source_verifiedChecks mode' ==> source_callsSound S cval env phi(source_pureKnot mode' k)) ==>
    (!d e out. source_runIota mode(source_pureKnot mode fuel)env d e=INR(SOME out) ==> source_redClaim S cval env phi d e out) /\
    (!d a b. source_structEtaCert(source_pureKnot mode fuel)env d a b=INR T ==> source_defeqClaim S cval env phi d a b)) ==>
   source_hereditaryServices S cval env phi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_PROJECTION_HEREDITARY THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_callsSound S cval env phi(source_pureKnot mode fuel)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LE_REFL];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_UNIT_CERTIFICATE]);;
let SOURCE_UNIT_KNOT = prove
 (`!S cval env phi. source_envServices S cval env phi /\
   source_projectionFields S cval env /\ source_unitTypes S cval env /\
   (!fuel mode. source_verifiedChecks mode /\
    (!k mode'. k<=fuel /\ source_verifiedChecks mode' ==> source_callsSound S cval env phi(source_pureKnot mode' k)) ==>
    (!d e out. source_runIota mode(source_pureKnot mode fuel)env d e=INR(SOME out) ==> source_redClaim S cval env phi d e out) /\
    (!d a b. source_structEtaCert(source_pureKnot mode fuel)env d a b=INR T ==> source_defeqClaim S cval env phi d a b)) ==>
   !fuel mode. source_verifiedChecks mode ==> source_callsSound S cval env phi(source_pureKnot mode fuel)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_KNOT_HEREDITARY_SOUND THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_UNIT_HEREDITARY THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_ENV_SERVICES]);;
let source_unit_knot_theorems = [
 "SOURCE_UNIT_HEREDITARY",SOURCE_UNIT_HEREDITARY;
 "SOURCE_UNIT_KNOT",SOURCE_UNIT_KNOT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE UNIT KNOT VERIFIED] %s\n%!" name)source_unit_knot_theorems;;
