(* Native and projection inference services are derived from installed static
   invariants. Only actual bounded general-recursion soundness remains below. *)
open Con_leche;;
open Source_semantic_services;;
open Source_native_certified_knot;;
open Source_projection_services;;
open Source_structure_knot;;
let SOURCE_STRUCTURE_CERTIFIED_KNOT = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   source_natCertified S cval env /\ source_wfCertified S cval env /\
   (natLit_wf env ==> source_natLitSupported env) /\ source_projectionScoped env /\
   source_projectionTypes S cval env /\ source_projectionFields S cval env /\
   source_unitTypes S cval env /\ source_etaValues S cval env /\
   (!fuel mode. source_verifiedChecks mode /\
    (!k mode'. k<=fuel /\ source_verifiedChecks mode' ==> source_callsSound S cval env phi(source_pureKnot mode' k)) ==>
    !d e out. source_runIota mode(source_pureKnot mode fuel)env d e=INR(SOME out) ==> source_redClaim S cval env phi d e out) ==>
   !fuel mode. source_verifiedChecks mode ==> source_callsSound S cval env phi(source_pureKnot mode fuel)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_TABLE_CERTIFIED_KNOT THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_STRUCTURE_HEREDITARY THEN ASM_REWRITE_TAC[]);;
let SOURCE_STRUCTURE_CERTIFIED_CORE = prove
 (`!S cval env phi mode. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   source_natCertified S cval env /\ source_wfCertified S cval env /\
   (natLit_wf env ==> source_natLitSupported env) /\ source_projectionScoped env /\
   source_projectionTypes S cval env /\ source_projectionFields S cval env /\
   source_unitTypes S cval env /\ source_etaValues S cval env /\
   (!fuel mode. source_verifiedChecks mode /\
    (!k mode'. k<=fuel /\ source_verifiedChecks mode' ==> source_callsSound S cval env phi(source_pureKnot mode' k)) ==>
    !d e out. source_runIota mode(source_pureKnot mode fuel)env d e=INR(SOME out) ==> source_redClaim S cval env phi d e out) /\
   source_verifiedChecks mode ==> source_callsSound S cval env phi(source_core mode)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_TABLE_CERTIFIED_CORE THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_STRUCTURE_HEREDITARY THEN ASM_REWRITE_TAC[]);;
let source_structure_services_theorems = [
 "SOURCE_STRUCTURE_CERTIFIED_KNOT",SOURCE_STRUCTURE_CERTIFIED_KNOT;
 "SOURCE_STRUCTURE_CERTIFIED_CORE",SOURCE_STRUCTURE_CERTIFIED_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE STRUCTURE SERVICES VERIFIED] %s\n%!" name)source_structure_services_theorems;;
