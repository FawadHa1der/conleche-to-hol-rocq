(* Projection reduction is a derived recursive service. Only the remaining
   iota and structure equality laws appear as separate obligations below. *)
open Con_leche;;
open Source_semantic_services;;
open Source_knot_sound;;
open Source_projection_fields;;
open Source_projection_reduction;;
let SOURCE_PROJECTION_CALLS = prove
 (`!S cval env phi mode r. SetTheory S /\ GradedEnvModel S env cval /\
   source_projectionFields S cval env /\ source_callsSound S cval env phi r ==>
   !d sn i e out. source_reduceProjCore mode r env d sn i e=INR(SOME out) ==>
   source_redClaim S cval env phi d(EProj sn i e)out`,
  REWRITE_TAC[SOURCE_CALLS_SOUND] THEN MESON_TAC[SOURCE_PROJECTION_REDUCTION]);;
let SOURCE_PROJECTION_RECURSIVE = prove
 (`!S cval env phi mode r. SetTheory S /\ GradedEnvModel S env cval /\
   source_projectionFields S cval env /\ source_callsSound S cval env phi r /\
   (!d e out. source_runIota mode r env d e=INR(SOME out) ==> source_redClaim S cval env phi d e out) /\
   (!d a b. source_structEtaCert r env d a b=INR T ==> source_defeqClaim S cval env phi d a b) /\
   (!d a b. source_structUnitCert r env d a b=INR T ==> source_defeqClaim S cval env phi d a b) ==>
   source_recursiveServices S cval env phi mode r`,
  REWRITE_TAC[SOURCE_RECURSIVE_SERVICES] THEN MESON_TAC[SOURCE_PROJECTION_CALLS]);;
let SOURCE_PROJECTION_HEREDITARY = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_projectionFields S cval env /\
   (!fuel mode. source_verifiedChecks mode /\
    (!k mode'. k<=fuel /\ source_verifiedChecks mode' ==> source_callsSound S cval env phi(source_pureKnot mode' k)) ==>
    (!d e out. source_runIota mode(source_pureKnot mode fuel)env d e=INR(SOME out) ==> source_redClaim S cval env phi d e out) /\
    (!d a b. source_structEtaCert(source_pureKnot mode fuel)env d a b=INR T ==> source_defeqClaim S cval env phi d a b) /\
    (!d a b. source_structUnitCert(source_pureKnot mode fuel)env d a b=INR T ==> source_defeqClaim S cval env phi d a b)) ==>
   source_hereditaryServices S cval env phi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_HEREDITARY_SERVICES] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_PROJECTION_RECURSIVE THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[LE_REFL]);;
let source_projection_recursive_theorems = [
 "SOURCE_PROJECTION_CALLS",SOURCE_PROJECTION_CALLS;
 "SOURCE_PROJECTION_RECURSIVE",SOURCE_PROJECTION_RECURSIVE;
 "SOURCE_PROJECTION_HEREDITARY",SOURCE_PROJECTION_HEREDITARY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTION RECURSIVE VERIFIED] %s\n%!" name)source_projection_recursive_theorems;;
