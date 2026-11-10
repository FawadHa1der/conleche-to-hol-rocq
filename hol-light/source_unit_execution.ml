(* Exact operational evidence for the source unitlike equality certificate. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_certificates;;
open Source_identity_unwrap;;
let SOURCE_UNIT_FINAL_RUN = prove
 (`!r env d a b. (match b with EForall A B -> INR F | _ -> source_call_defeq r env d a b)=INR T <=>
   (!A B. ~(b=EForall A B)) /\ source_call_defeq r env d a b=INR T`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `b:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[injectivity "sum";distinctness "kexpr";injectivity "kexpr"] THEN MESON_TAC[]);;
let SOURCE_UNIT_RUN = prove
 (`!r env d a b. source_structUnitCert r env d a b=INR T ==>
   ?ta wta tb wtb tn us cv caps.
    source_call_inferio r env d a=INR ta /\ source_call_whnf r env d ta=INR wta /\
    getAppFn wta=EConst tn us /\ Env_find env tn=SOME(CIIndAll cv caps) /\
    caps_unitlike caps /\ ~(MEM tn source_reservedBasisNames) /\
    LENGTH(getAppArgs wta)=caps_unitParams caps /\ LENGTH us=LENGTH(cv_lparams cv) /\
    source_call_inferio r env d b=INR tb /\ source_call_whnf r env d tb=INR wtb /\
    (!A B. ~(wtb=EForall A B)) /\ source_call_defeq r env d wta wtb=INR T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_STRUCT_UNIT_CERT;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `ta:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `wta:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  (source_identity_match_case_tac THEN ASM_REWRITE_TAC[injectivity "sum"]) THEN
  (source_identity_match_case_tac THEN ASM_REWRITE_TAC[injectivity "sum"]) THEN
  (source_identity_match_case_tac THEN ASM_REWRITE_TAC[injectivity "sum"]) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"]) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_UNIT_FINAL_RUN] THEN ASM_MESON_TAC[]);;
let SOURCE_UNIT_FORMER_NONPI = prove
 (`!e tn us A B. getAppFn e=EConst tn us ==> ~(e=EForall A B)`,
  MESON_TAC[getAppFn;distinctness "kexpr"]);;
let source_unit_execution_theorems = [
 "SOURCE_UNIT_FINAL_RUN",SOURCE_UNIT_FINAL_RUN;
 "SOURCE_UNIT_RUN",SOURCE_UNIT_RUN;
 "SOURCE_UNIT_FORMER_NONPI",SOURCE_UNIT_FORMER_NONPI];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE UNIT EXECUTION VERIFIED] %s\n%!" name)source_unit_execution_theorems;;
