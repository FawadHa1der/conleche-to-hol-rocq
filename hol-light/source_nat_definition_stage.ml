(* Full source definition branch, including the ordered WF certificate gate. *)
open Con_leche;;
open Source_inference;;
open Source_declaration_checks;;
open Source_value_install;;
open Source_value_scope;;
open Source_native;;
open Source_nat_pins;;
open Source_nat_structural;;
open Source_nat_install_facts;;
open Source_nat_invariant;;
open Source_nat_certified_install;;
open Source_nat_wf_checks;;
open Source_nat_wf_runs;;
let SOURCE_CHECK_DEFN_NATIVE = new_definition
 `source_checkDefnNative r pins env cv value hint=
   source_bind(source_checkDefnStructural r env cv value hint)(\out.
   source_bind(if MEM(cv_name cv)source_natWfNames then source_checkDivModPin r pins env out(cv_name cv) else INR T)(\unused. INR out))`;;
let SOURCE_DEFN_NATIVE_RUN = prove
 (`!r pins env cv value hint out. source_checkDefnNative r pins env cv value hint=INR out <=>
   source_checkDefnStructural r env cv value hint=INR out /\
   (MEM(cv_name cv)source_natWfNames ==> source_checkDivModPin r pins env out(cv_name cv)=INR T)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_DEFN_NATIVE; SOURCE_BIND_SUCCESS; injectivity "sum"] THEN
  ASM_CASES_TAC `MEM(cv_name cv)source_natWfNames` THEN ASM_REWRITE_TAC[] THEN MESON_TAC[SOURCE_WF_PIN_UNIT]);;
let SOURCE_DEFN_NATIVE_MODEL = prove
 (`!S cval env r pins cv value hint out. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!phi. source_callsSound S cval env phi r) /\ source_natCertified S cval env /\
   source_checkDefnNative r pins env cv value hint=INR out ==>
   GradedEnvModel S out(extend_cval(cv_name cv)(source_valueReading S cval env value)cval) /\
   source_envScoped out /\ source_natCertified S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  MESON_TAC[SOURCE_DEFN_NATIVE_RUN; SOURCE_DEFN_STRUCTURAL_MODEL; SOURCE_NAT_CERTIFIED_DEFINITION]);;
let SOURCE_DEFN_NATIVE_WF_PINS = prove
 (`!r pins env cv value hint out. source_checkDefnNative r pins env cv value hint=INR out /\ MEM(cv_name cv)source_natWfNames ==>
   source_natOpGuard out(cv_name cv) /\ source_natOpStoredOk out(cv_name cv) /\ source_divModEnvGuard out(cv_name cv)`,
  MESON_TAC[SOURCE_DEFN_NATIVE_RUN; SOURCE_WF_PIN_RUN; SOURCE_WF_ENV_GUARD; SOURCE_NAT_OP_DEPS_SELF; GSYM ALL_MEM]);;
let SOURCE_DEFN_NATIVE_WF_CERTIFICATES = prove
 (`!r pins env cv value hint out. source_checkDefnNative r pins env cv value hint=INR out /\ MEM(cv_name cv)source_natWfNames ==>
   ?ps. MEM ps pins /\ source_divModPinGuard ps env(cv_name cv) /\ source_divModCertsGuard ps env(cv_name cv)value /\
    source_checkTypePins r env(source_divModTypePins ps(cv_name cv))=INR T /\
    source_call_defeq r env 0 value(source_divModDeclPin ps(cv_name cv))=INR T /\
    source_wfCertAccepted r env(cv_name cv)value(source_divModCertStmts(cv_name cv))(source_divModCertProofs ps(cv_name cv))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_DEFN_NATIVE_RUN; SOURCE_DEFN_STRUCTURAL_RUN; SOURCE_CHECK_DEFN_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkDivModPinLoop r env(cv_name cv)value pins=INR T` ASSUME_TAC THENL
   [MP_TAC(SPECL [`r:source_calls`;`pins:nat_pin_set list`;`env:kenv`;`out:kenv`;`cv_name cv`] SOURCE_WF_PIN_RUN) THEN
    ASM_REWRITE_TAC[SOURCE_NAT_DEFINITION_OWN_LOOKUP; injectivity "option"; injectivity "constant_info"] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_WF_LOOP_WITNESS; SOURCE_WF_AT_RUN; SOURCE_WF_CERTS_RUN]);;
let source_nat_definition_stage_theorems = [
 "SOURCE_DEFN_NATIVE_RUN",SOURCE_DEFN_NATIVE_RUN;
 "SOURCE_DEFN_NATIVE_MODEL",SOURCE_DEFN_NATIVE_MODEL;
 "SOURCE_DEFN_NATIVE_WF_PINS",SOURCE_DEFN_NATIVE_WF_PINS;
 "SOURCE_DEFN_NATIVE_WF_CERTIFICATES",SOURCE_DEFN_NATIVE_WF_CERTIFICATES];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT DEFINITION STAGE VERIFIED] %s\n%!" name) source_nat_definition_stage_theorems;;
