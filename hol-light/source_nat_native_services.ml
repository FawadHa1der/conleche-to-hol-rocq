(* Discharge both native services from the accepted certificate invariants. *)
open Con_leche;;
open Source_native;;
open Source_native_sound;;
open Source_native_execution;;
open Source_nat_pins;;
open Source_nat_signatures;;
open Source_nat_invariant;;
open Source_nat_wf_invariant;;
open Source_nat_native_result;;
let SOURCE_STRUCTURAL_CERTIFIED_PINS = prove
 (`!S cval env c. source_natCertified S cval env /\ MEM c source_natOpNames /\ source_natOpStored env c ==>
   source_natOpGuard env c /\ source_natOpStoredOk env c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`\n:kname. 0`;`c:kname`] (REWRITE_RULE[SOURCE_NAT_CERTIFIED](ASSUME `source_natCertified S cval env`))) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN ASM_MESON_TAC[SOURCE_NAT_OP_DEPS_SELF]);;
let SOURCE_NATIVE_CERTIFIED_PINS = prove
 (`!S cval env c. source_natCertified S cval env /\ source_wfCertified S cval env /\
   MEM c source_natBinaryNames /\ source_natOpStored env c ==> source_natOpGuard env c /\ source_natOpStoredOk env c`,
  MESON_TAC[SOURCE_NATIVE_BINARY_PARTITION;SOURCE_STRUCTURAL_CERTIFIED_PINS;SOURCE_WF_CERTIFIED_PINS]);;
let SOURCE_NATIVE_CERTIFIED_SIGNATURES = prove
 (`!S cval env. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\ source_wfCertified S cval env ==>
   !phi. source_nativeSignatures S cval env phi`,
  MESON_TAC[SOURCE_NAT_SIGNATURES_FROM_PINS;SOURCE_NATIVE_CERTIFIED_PINS]);;
let SOURCE_NATIVE_CERTIFIED_EXECUTION = prove
 (`!S cval r env phi d e out. SetTheory S /\ GradedEnvModel S env cval /\
   source_natCertified S cval env /\ source_wfCertified S cval env /\
   (!a b. source_call_whnf r env d a=INR b ==> source_redClaim S cval env phi d a b) /\
   source_reduceNat r env d e=INR(SOME out) ==> source_redClaim S cval env phi d e out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_NATIVE_BODY_SOUND THEN EXISTS_TAC `r:source_calls` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NATIVE_CERTIFIED_SIGNATURES;SOURCE_NATIVE_CERTIFIED_GROUND]);;
let source_nat_native_services_theorems = [
 "SOURCE_STRUCTURAL_CERTIFIED_PINS",SOURCE_STRUCTURAL_CERTIFIED_PINS;
 "SOURCE_NATIVE_CERTIFIED_PINS",SOURCE_NATIVE_CERTIFIED_PINS;
 "SOURCE_NATIVE_CERTIFIED_SIGNATURES",SOURCE_NATIVE_CERTIFIED_SIGNATURES;
 "SOURCE_NATIVE_CERTIFIED_EXECUTION",SOURCE_NATIVE_CERTIFIED_EXECUTION];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT NATIVE SERVICES VERIFIED] %s\n%!" name) source_nat_native_services_theorems;;
