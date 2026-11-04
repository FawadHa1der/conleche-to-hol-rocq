(* Semantic claims obtained from actual successful WF certificate calls. *)
open Con_leche;;
open Source_constants;;
open Source_defeq_body;;
open Source_semantic_services;;
open Source_checked_term;;
open Source_nat_wf_pins;;
open Source_nat_wf_checks;;
open Source_nat_wf_runs;;
let SOURCE_WF_CLAIM = new_definition
 `source_wfClaim S cval env phi c value st proof <=> source_divModCertGuard env c value(FST st)(SND st)proof /\
   ?ty. source_fullClaim S cval env phi 4
      (source_divModCertApplied(source_substConstAll c value proof)(MAP(source_substConst0 c value)(FST st)))ty /\
    source_defeqClaim S cval env phi 4 ty(source_substConst0 c value(SND st))`;;
let SOURCE_WF_CLAIMS = new_recursive_definition list_RECURSION
 `(!S cval env phi c value proofs. source_wfClaims S cval env phi c value [] proofs <=> proofs=[]) /\
  (!S cval env phi c value st rest proofs. source_wfClaims S cval env phi c value(CONS st rest)proofs <=>
    match proofs with [] -> F | CONS proof prest -> source_wfClaim S cval env phi c value st proof /\ source_wfClaims S cval env phi c value rest prest)`;;
let SOURCE_WF_PROOF_SCOPE = prove
 (`!env c value hyps eqE proof. source_divModCertGuard env c value hyps eqE proof ==>
   source_closedWithParams [](source_substConstAll c value proof)`,
  REWRITE_TAC[SOURCE_WF_CERT_GUARD; LET_DEF; LET_END_DEF; SOURCE_CLOSED_WITH_PARAMS; SOURCE_HAS_FVAR] THEN MESON_TAC[]);;
let SOURCE_WF_ACCEPTED_CLAIMS = prove
 (`!sts S cval env phi r c value proofs. source_callsSound S cval env phi r /\ source_wfCertAccepted r env c value sts proofs ==>
   source_wfClaims S cval env phi c value sts proofs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `proofs:kexpr list` (cases "list")) THEN
  ASM_REWRITE_TAC[SOURCE_WF_CERT_ACCEPTED; SOURCE_WF_CLAIMS; distinctness "list"; SOURCE_WF_CLAIM] THEN
  ASM_MESON_TAC[SOURCE_CALLS_SOUND]);;
let SOURCE_WF_REALIZES = prove
 (`!S cval env phi c value st proof Gamma rho. SetTheory S /\ source_wfClaim S cval env phi c value st proof /\
   source_iotaGood S cval env phi 4 Gamma rho
    (source_divModCertApplied(source_substConstAll c value proof)(MAP(source_substConst0 c value)(FST st))) /\
   source_iotaGood S cval env phi 4 Gamma rho(source_substConst0 c value(SND st)) /\ GSat S cval env Gamma phi rho /\
   source_gradedTy S cval env phi rho(source_readAt 4(source_substConst0 c value(SND st))) ==>
   GradedDenoted S cval env(source_readAt 4(source_divModCertApplied(source_substConstAll c value proof)(MAP(source_substConst0 c value)(FST st))))phi rho /\
   st_mem S (interp S cval env(source_readAt 4(source_divModCertApplied(source_substConstAll c value proof)(MAP(source_substConst0 c value)(FST st))))phi rho)
    (interp S cval env(source_readAt 4(source_substConst0 c value(SND st)))phi rho)`,
  REWRITE_TAC[SOURCE_WF_CLAIM] THEN MESON_TAC[SOURCE_CHECKED_TERM]);;
let SOURCE_WF_SELECTED_CLAIMS = prove
 (`!S cval env phi r pins out c. source_callsSound S cval env phi r /\ source_checkDivModPin r pins env out c=INR T ==>
   ?cv value hint ps. Env_find out c=SOME(CIDefn cv value hint) /\ MEM ps pins /\ source_divModPinGuard ps env c /\
    source_divModCertsGuard ps env c value /\
    ALL(\p. source_defeqClaim S cval env phi 0(source_typePinStored env(FST p))(SND p))(source_divModTypePins ps c) /\
    source_defeqClaim S cval env phi 0 value(source_divModDeclPin ps c) /\
    source_wfClaims S cval env phi c value(source_divModCertStmts c)(source_divModCertProofs ps c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WF_PIN_RUN] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pins:nat_pin_set list`;`r:source_calls`;`env:kenv`;`c:kname`;`value:kexpr`] SOURCE_WF_LOOP_WITNESS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`cv:constant_val`;`value:kexpr`;`hint:reducibility_hint`;`ps:nat_pin_set`] THEN
  ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `source_checkTypePins r env(source_divModTypePins ps c)=INR T /\
    source_call_defeq r env 0 value(source_divModDeclPin ps c)=INR T /\
    source_wfCertAccepted r env c value(source_divModCertStmts c)(source_divModCertProofs ps c)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_WF_AT_RUN; SOURCE_WF_CERTS_RUN]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_WF_TYPES_RUN; GSYM ALL_MEM; SOURCE_CALLS_SOUND];
    ASM_MESON_TAC[SOURCE_CALLS_SOUND]; ASM_MESON_TAC[SOURCE_WF_ACCEPTED_CLAIMS]]);;
let source_nat_wf_claims_theorems = [
 "SOURCE_WF_PROOF_SCOPE",SOURCE_WF_PROOF_SCOPE;
 "SOURCE_WF_ACCEPTED_CLAIMS",SOURCE_WF_ACCEPTED_CLAIMS;
 "SOURCE_WF_REALIZES",SOURCE_WF_REALIZES;
 "SOURCE_WF_SELECTED_CLAIMS",SOURCE_WF_SELECTED_CLAIMS];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF CLAIMS VERIFIED] %s\n%!" name) source_nat_wf_claims_theorems;;
