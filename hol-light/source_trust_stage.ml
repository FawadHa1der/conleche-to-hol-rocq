(* Source opaque identity checks, with both pre-insertion equality certificates
   and the exact Unsupported/Internal classification of the two failures. *)
open Con_leche;;
open Source_syntax;;
open Source_parameters;;
open Source_claims;;
open Source_inference;;
open Source_lambda;;
open Source_declaration_checks;;
open Source_semantic_services;;
open Source_value_install;;
open Source_value_scope;;
open Source_trust_pins;;
let SOURCE_REDUCE_DECL_PIN = new_definition
 `source_reduceDeclPin c=ELam (source_reduceElemTy c)(EBVar 0)`;;
let SOURCE_REDUCE_PIN_GUARD = new_definition
 `source_reducePinGuard env c <=> source_bvarBound(source_reduceDeclPin c)=0 /\ ~source_hasFvar(source_reduceDeclPin c) /\
   source_exprParams [] (source_reduceDeclPin c) /\ source_constsResolve env (source_reduceDeclPin c)`;;
let SOURCE_REDUCE_CERT_VAR = new_definition
 `source_reduceCertVar c=EFVar 0 (source_reduceElemTy c)`;;
let SOURCE_CHECK_REDUCE_PIN = new_definition
 `source_checkReducePin r env env2 c value=
   source_bind(source_guard (source_reduceStoredOk env2 c /\ source_reduceElemOk env c) SourceUnsupported SourceCoreReductionUnsupported)(\unused.
   source_bind(source_guard (source_reducePinGuard env c) SourceUnsupported SourceUnresolvedConstant)(\unused.
   source_bind(source_call_defeq r env 0 value(source_reduceDeclPin c))(\okPin.
   source_bind(source_guard okPin SourceUnsupported SourceCoreReductionUnsupported)(\unused.
   source_bind(source_call_defeq r env 1 (EApp value(source_reduceCertVar c))(source_reduceCertVar c))(\ok.
     source_guard ok SourceInternal SourceCoreReductionUnsupported)))))`;;
let SOURCE_CHECK_OPAQUE_STAGE = new_definition
 `source_checkOpaqueStage r env cv value=
   source_bind(source_checkConstantVal r env cv)(\unused.
   source_bind(source_checkOpaqueVal r env cv value)(\env2.
   source_bind(if MEM(cv_name cv)source_reduceOpNames then source_checkReducePin r env env2 (cv_name cv)value else INR T)
     (\unused. INR env2)))`;;
let SOURCE_CHECK_CONSTANT_UNIT = prove
 (`!r env cv x. source_checkConstantVal r env cv=INR x ==> x=T`,
  REWRITE_TAC[SOURCE_CHECK_CONSTANT; SOURCE_BIND_SUCCESS; injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_CHECK_REDUCE_UNIT = prove
 (`!r env env2 c value x. source_checkReducePin r env env2 c value=INR x ==> x=T`,
  REWRITE_TAC[SOURCE_CHECK_REDUCE_PIN; SOURCE_BIND_SUCCESS; SOURCE_GUARD_RUN] THEN MESON_TAC[]);;
let SOURCE_CHECK_REDUCE_CERTIFICATES = prove
 (`!r env env2 c value. source_checkReducePin r env env2 c value=INR T <=>
   source_reduceStoredOk env2 c /\ source_reduceElemOk env c /\ source_reducePinGuard env c /\
   source_call_defeq r env 0 value(source_reduceDeclPin c)=INR T /\
   source_call_defeq r env 1 (EApp value(source_reduceCertVar c))(source_reduceCertVar c)=INR T`,
  REWRITE_TAC[SOURCE_CHECK_REDUCE_PIN; SOURCE_BIND_SUCCESS; SOURCE_GUARD_RUN] THEN MESON_TAC[]);;
let SOURCE_CHECK_OPAQUE_STAGE_RUN = prove
 (`!r env cv value out. source_checkOpaqueStage r env cv value=INR out <=>
   source_checkConstantVal r env cv=INR T /\ source_checkOpaqueVal r env cv value=INR out /\
   (MEM(cv_name cv)source_reduceOpNames ==> source_checkReducePin r env out (cv_name cv)value=INR T)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_OPAQUE_STAGE; SOURCE_BIND_SUCCESS; injectivity "sum"] THEN
  ASM_CASES_TAC `MEM(cv_name cv)source_reduceOpNames` THEN ASM_REWRITE_TAC[injectivity "sum"] THEN
  MESON_TAC[SOURCE_CHECK_CONSTANT_UNIT; SOURCE_CHECK_REDUCE_UNIT]);;
let SOURCE_CHECK_OPAQUE_STAGE_MODEL = prove
 (`!S cval env r cv value out. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!phi. source_callsSound S cval env phi r) /\ source_checkOpaqueStage r env cv value=INR out ==>
   GradedEnvModel S out (extend_cval (cv_name cv) (source_valueReading S cval env value) cval) /\ source_envScoped out`,
  REWRITE_TAC[SOURCE_CHECK_OPAQUE_STAGE_RUN] THEN MESON_TAC[SOURCE_OPAQUE_INSTALL; SOURCE_SCOPE_OPAQUE]);;
let SOURCE_REDUCE_CERTIFICATE_CLAIMS = prove
 (`!S cval env phi r env2 c value. source_callsSound S cval env phi r /\ source_checkReducePin r env env2 c value=INR T ==>
   source_defeqClaim S cval env phi 0 value(source_reduceDeclPin c) /\
   source_defeqClaim S cval env phi 1 (EApp value(source_reduceCertVar c))(source_reduceCertVar c)`,
  REWRITE_TAC[SOURCE_CALLS_SOUND; SOURCE_CHECK_REDUCE_CERTIFICATES] THEN MESON_TAC[]);;
let SOURCE_REDUCE_STORED_DECLINE = prove
 (`!r env env2 c value. ~(source_reduceStoredOk env2 c /\ source_reduceElemOk env c) ==>
   source_checkReducePin r env env2 c value=source_fail SourceUnsupported SourceCoreReductionUnsupported`,
  SIMP_TAC[SOURCE_CHECK_REDUCE_PIN; SOURCE_GUARD; SOURCE_BIND_INL; SOURCE_FAIL]);;
let SOURCE_REDUCE_PIN_DECLINE = prove
 (`!r env env2 c value. source_reduceStoredOk env2 c /\ source_reduceElemOk env c /\ source_reducePinGuard env c /\
   source_call_defeq r env 0 value(source_reduceDeclPin c)=INR F ==>
   source_checkReducePin r env env2 c value=source_fail SourceUnsupported SourceCoreReductionUnsupported`,
  SIMP_TAC[SOURCE_CHECK_REDUCE_PIN; SOURCE_GUARD; SOURCE_BIND_INR; SOURCE_BIND_INL; SOURCE_FAIL]);;
let SOURCE_REDUCE_APPLY_INTERNAL = prove
 (`!r env env2 c value. source_reduceStoredOk env2 c /\ source_reduceElemOk env c /\ source_reducePinGuard env c /\
   source_call_defeq r env 0 value(source_reduceDeclPin c)=INR T /\
   source_call_defeq r env 1 (EApp value(source_reduceCertVar c))(source_reduceCertVar c)=INR F ==>
   source_checkReducePin r env env2 c value=source_fail SourceInternal SourceCoreReductionUnsupported`,
  SIMP_TAC[SOURCE_CHECK_REDUCE_PIN; SOURCE_GUARD; SOURCE_BIND_INR; SOURCE_BIND_INL; SOURCE_FAIL]);;
let source_trust_stage_theorems = [
 "SOURCE_CHECK_CONSTANT_UNIT",SOURCE_CHECK_CONSTANT_UNIT;
 "SOURCE_CHECK_REDUCE_UNIT",SOURCE_CHECK_REDUCE_UNIT;
 "SOURCE_CHECK_REDUCE_CERTIFICATES",SOURCE_CHECK_REDUCE_CERTIFICATES;
 "SOURCE_CHECK_OPAQUE_STAGE_RUN",SOURCE_CHECK_OPAQUE_STAGE_RUN;
 "SOURCE_CHECK_OPAQUE_STAGE_MODEL",SOURCE_CHECK_OPAQUE_STAGE_MODEL;
 "SOURCE_REDUCE_CERTIFICATE_CLAIMS",SOURCE_REDUCE_CERTIFICATE_CLAIMS;
 "SOURCE_REDUCE_STORED_DECLINE",SOURCE_REDUCE_STORED_DECLINE;
 "SOURCE_REDUCE_PIN_DECLINE",SOURCE_REDUCE_PIN_DECLINE;
 "SOURCE_REDUCE_APPLY_INTERNAL",SOURCE_REDUCE_APPLY_INTERNAL];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE TRUST STAGE VERIFIED] %s\n%!" name) source_trust_stage_theorems;;
