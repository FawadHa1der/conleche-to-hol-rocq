(* The actual mutual source checker consumes the native laws derived from
   accepted certificates. Remaining structural services stay explicit. *)
open Con_leche;;
open Source_semantic_services;;
open Source_knot_sound;;
open Source_value_scope;;
open Source_nat_native_services;;
let SOURCE_CERTIFIED_ENV_SERVICES = new_definition
 `source_certifiedEnvServices S cval env phi <=> SetTheory S /\ GradedEnvModel S env cval /\
   source_envScoped env /\ source_natCertified S cval env /\ source_wfCertified S cval env /\
   (natLit_wf env ==> source_natLitSupported env) /\
   (!d sn i sub ty ty' T. source_inferProjection env sn i sub ty'=INR T /\
     source_fullClaim S cval env phi d sub ty /\ source_redClaim S cval env phi d ty ty' ==>
     source_fullClaim S cval env phi d (EProj sn i sub) T) /\
   (!d sn i sub ty ty' T. source_inferProjection env sn i sub ty'=INR T /\
     source_ioClaim S cval env phi d sub ty /\ source_redClaim S cval env phi d ty ty' /\
     (!A B. ty=EForall A B ==> ty'=ty) ==>
     source_ioClaim S cval env phi d (EProj sn i sub) T)`;;
let SOURCE_CERTIFIED_SERVICES_REALIZED = prove
 (`!S cval env phi. source_certifiedEnvServices S cval env phi ==> source_envServices S cval env phi`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CERTIFIED_ENV_SERVICES;SOURCE_ENV_SERVICES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_SCOPE_DECLARATION;SOURCE_SCOPE_DEFINITION;
    SOURCE_NATIVE_CERTIFIED_GROUND;SOURCE_NATIVE_CERTIFIED_SIGNATURES]);;
let SOURCE_NATIVE_CERTIFIED_KNOT = prove
 (`!S cval env phi. source_certifiedEnvServices S cval env phi /\ source_hereditaryServices S cval env phi ==>
   !fuel mode. source_verifiedChecks mode ==> source_callsSound S cval env phi(source_pureKnot mode fuel)`,
  MESON_TAC[SOURCE_CERTIFIED_SERVICES_REALIZED;SOURCE_KNOT_HEREDITARY_SOUND]);;
let SOURCE_NATIVE_CERTIFIED_CORE = prove
 (`!S cval env phi mode. source_certifiedEnvServices S cval env phi /\ source_hereditaryServices S cval env phi /\
   source_verifiedChecks mode ==> source_callsSound S cval env phi(source_core mode)`,
  MESON_TAC[SOURCE_CERTIFIED_SERVICES_REALIZED;SOURCE_CORE_SOUND]);;
let source_native_certified_knot_theorems = [
 "SOURCE_CERTIFIED_SERVICES_REALIZED",SOURCE_CERTIFIED_SERVICES_REALIZED;
 "SOURCE_NATIVE_CERTIFIED_KNOT",SOURCE_NATIVE_CERTIFIED_KNOT;
 "SOURCE_NATIVE_CERTIFIED_CORE",SOURCE_NATIVE_CERTIFIED_CORE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NATIVE CERTIFIED KNOT VERIFIED] %s\n%!" name) source_native_certified_knot_theorems;;
