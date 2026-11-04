(* Extract the actual pre-insertion checks from a successful WF variant. *)
open Con_leche;;
open Source_inference;;
open Source_stuck_cases;;
open Source_nat_wf_pins;;
open Source_nat_wf_checks;;
let SOURCE_WF_CERT_ACCEPTED = new_recursive_definition list_RECURSION
 `(!r env c value proofs. source_wfCertAccepted r env c value [] proofs <=> proofs=[]) /\
  (!r env c value st rest proofs. source_wfCertAccepted r env c value(CONS st rest)proofs <=>
   match proofs with [] -> F | CONS proof prest ->
    source_divModCertGuard env c value(FST st)(SND st)proof /\
    (?ty. source_call_infer r env 4(source_divModCertApplied(source_substConstAll c value proof)(MAP(source_substConst0 c value)(FST st)))=INR ty /\
      source_call_defeq r env 4 ty(source_substConst0 c value(SND st))=INR T) /\
    source_wfCertAccepted r env c value rest prest)`;;
let SOURCE_WF_CERTS_RUN = prove
 (`!sts r env c value proofs. source_checkDivModCerts r env c value sts proofs=INR T <=>
   source_wfCertAccepted r env c value sts proofs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `proofs:kexpr list` (cases "list")) THEN
  ASM_REWRITE_TAC[SOURCE_WF_CHECK_CERTS; SOURCE_WF_CERT_ACCEPTED; distinctness "list"; injectivity "sum"] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS; EXISTS_BOOL_THM; injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_WF_CERTS_LENGTH = prove
 (`!sts r env c value proofs. source_wfCertAccepted r env c value sts proofs ==> LENGTH sts=LENGTH proofs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `proofs:kexpr list` (cases "list")) THEN
  ASM_REWRITE_TAC[SOURCE_WF_CERT_ACCEPTED; distinctness "list"; LENGTH] THEN ASM_MESON_TAC[]);;
let SOURCE_WF_AT_RUN = prove
 (`!r env c value ps. source_checkDivModPinAt r env c value ps=INR T <=>
   source_checkTypePins r env(source_divModTypePins ps c)=INR T /\
   source_call_defeq r env 0 value(source_divModDeclPin ps c)=INR T /\
   source_checkDivModCerts r env c value(source_divModCertStmts c)(source_divModCertProofs ps c)=INR T`,
  REWRITE_TAC[SOURCE_WF_CHECK_AT; SOURCE_BIND_SUCCESS; EXISTS_BOOL_THM; injectivity "sum"]);;
let SOURCE_WF_LOOP_UNIT = prove
 (`!pins r env c value x. source_checkDivModPinLoop r env c value pins=INR x ==> x=T`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WF_CHECK_LOOP; SOURCE_FAIL; distinctness "sum"] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS; EXISTS_BOOL_THM; injectivity "sum"] THEN ASM_MESON_TAC[]);;
let SOURCE_WF_LOOP_WITNESS = prove
 (`!pins r env c value. source_checkDivModPinLoop r env c value pins=INR T ==>
   ?ps. MEM ps pins /\ source_divModPinGuard ps env c /\ source_divModCertsGuard ps env c value /\ source_checkDivModPinAt r env c value ps=INR T`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WF_CHECK_LOOP; SOURCE_FAIL; distinctness "sum"; MEM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS; EXISTS_BOOL_THM; injectivity "sum"] THEN ASM_MESON_TAC[]);;
let SOURCE_WF_PIN_RUN = prove
 (`!r pins env out c. source_checkDivModPin r pins env out c=INR T <=>
   source_divModEnvGuard out c /\ ?cv value hint. Env_find out c=SOME(CIDefn cv value hint) /\ source_checkDivModPinLoop r env c value pins=INR T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WF_CHECK_PIN] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FAIL; distinctness "sum"] THEN
  STRUCT_CASES_TAC(ISPEC `Env_find out c` (cases "option")) THEN
  REWRITE_TAC[distinctness "option"; injectivity "option"; SOURCE_FAIL; distinctness "sum"] THEN
  STRUCT_CASES_TAC(ISPEC `a:constant_info` (cases "constant_info")) THEN
  REWRITE_TAC[distinctness "constant_info"; injectivity "constant_info"; SOURCE_FAIL; distinctness "sum"] THEN MESON_TAC[]);;
let SOURCE_WF_PIN_UNIT = prove
 (`!r pins env out c x. source_checkDivModPin r pins env out c=INR x ==> x=T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WF_CHECK_PIN] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FAIL; distinctness "sum"] THEN
  STRUCT_CASES_TAC(ISPEC `Env_find out c` (cases "option")) THEN
  REWRITE_TAC[SOURCE_FAIL; distinctness "sum"] THEN
  STRUCT_CASES_TAC(ISPEC `a:constant_info` (cases "constant_info")) THEN
  REWRITE_TAC[SOURCE_FAIL; distinctness "sum"] THEN MESON_TAC[SOURCE_WF_LOOP_UNIT]);;
let source_nat_wf_runs_theorems = [
 "SOURCE_WF_CERTS_RUN",SOURCE_WF_CERTS_RUN;
 "SOURCE_WF_CERTS_LENGTH",SOURCE_WF_CERTS_LENGTH;
 "SOURCE_WF_AT_RUN",SOURCE_WF_AT_RUN;
 "SOURCE_WF_LOOP_UNIT",SOURCE_WF_LOOP_UNIT;
 "SOURCE_WF_LOOP_WITNESS",SOURCE_WF_LOOP_WITNESS;
 "SOURCE_WF_PIN_RUN",SOURCE_WF_PIN_RUN;
 "SOURCE_WF_PIN_UNIT",SOURCE_WF_PIN_UNIT];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF RUNS VERIFIED] %s\n%!" name) source_nat_wf_runs_theorems;;
