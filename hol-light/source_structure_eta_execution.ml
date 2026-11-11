(* The exact source structure-eta certificate exposes its stored caps,
   universe comparison and two checked argument-list comparisons. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_quick;;
open Source_certificates;;
open Source_identity_unwrap;;
let SOURCE_STRUCTURE_ETA_WITH_RUN = prove
 (`!r env d a b wtb. source_structEtaCertWith r env d a b wtb=INR T ==>
   ?c us ctor np nf tn vs former caps.
    getAppFn a=EConst c us /\ Env_find env c=SOME(CICtor ctor np nf) /\
    LENGTH(getAppArgs a)=np+nf /\ getAppFn wtb=EConst tn vs /\ Env_find env tn=SOME(CIIndAll former caps) /\
    caps_eta caps /\ caps_etaCtor caps=c /\ ~(MEM tn source_reservedBasisNames) /\ ~(MEM c source_reservedBasisNames) /\
    LENGTH(getAppArgs wtb)=caps_etaParams caps /\ LENGTH vs=LENGTH(cv_lparams former) /\
    cv_lparams ctor=cv_lparams former /\ source_towerSlotsAll env tn(caps_etaFields caps) /\
    uc_equivList us vs=SOME T /\
    source_defEqList r env d(rule_take(caps_etaParams caps)(getAppArgs a))(getAppArgs wtb)=INR T /\
    source_defEqList r env d(rule_drop(caps_etaParams caps)(getAppArgs a))
      (MAP(\j. EProj tn j b)(source_indices(caps_etaFields caps)))=INR T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_STRUCT_ETA_WITH] THEN
  REPEAT(source_identity_match_case_tac THEN ASM_REWRITE_TAC[injectivity "sum"]) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"]) THEN
  REWRITE_TAC[SOURCE_BOOL_BIND_SUCCESS;SOURCE_LIFT_FUELED_TRUE] THEN ASM_MESON_TAC[]);;
let SOURCE_STRUCTURE_ETA_RUN = prove
 (`!r env d a b. source_structEtaCert r env d a b=INR T ==>
   ?tb wtb. source_call_inferio r env d b=INR tb /\ source_call_whnf r env d tb=INR wtb /\
    source_structEtaCertWith r env d a b wtb=INR T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_STRUCT_ETA_CERT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum";SOURCE_BIND_SUCCESS] THEN MESON_TAC[]);;
let source_structure_eta_execution_theorems = [
 "SOURCE_STRUCTURE_ETA_WITH_RUN",SOURCE_STRUCTURE_ETA_WITH_RUN;
 "SOURCE_STRUCTURE_ETA_RUN",SOURCE_STRUCTURE_ETA_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE STRUCTURE ETA EXECUTION VERIFIED] %s\n%!" name)source_structure_eta_execution_theorems;;
