(* K.53' execution exposes the recorded recursive telescope, target
   constant, erased index agreement and actual class-parameter check. *)
open Con_leche;;
open Source_class_fields;;
open Source_identity_unwrap;;
let SOURCE_TARGET_K53_RUN = prove
 (`!r env p tys mc tele majDom f.
   source_targetK53 r env p tys mc tele majDom f=INR T ==>
   ?teleW leafW n usW us.
    source_stripPis(LENGTH tele)f=SOME(teleW,leafW) /\
    MAP source_eraseFVarTys teleW=MAP source_eraseFVarTys tele /\
    getAppFn leafW=EConst n usW /\ getAppFn majDom=EConst n us /\
    LENGTH(getAppArgs leafW)=LENGTH(getAppArgs majDom) /\
    MAP source_eraseFVarTys(source_drop(source_majorNumParams mc)(getAppArgs leafW))=
     MAP source_eraseFVarTys(source_drop(source_majorNumParams mc)(getAppArgs majDom)) /\
    source_nestOcc(source_memberNames p)0 0(mkAppN(EConst n usW)(source_take(source_majorNumParams mc)(getAppArgs leafW))) /\
    source_targetClassMatch r env p tys(source_majorOpeners mc)(source_majorLevels mc)(source_majorArgs mc)usW
     (source_take(source_majorNumParams mc)(getAppArgs leafW))=INR T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TARGET_K53] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `q:kexpr list#kexpr` ASSUME_TAC)
    (ISPEC `source_stripPis(LENGTH(tele:kexpr list))f`(cases "option")) THEN
  ASM_REWRITE_TAC[injectivity "sum"] THEN
  MP_TAC(ISPEC `q:kexpr list#kexpr` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `teleW:kexpr list`(X_CHOOSE_THEN `leafW:kexpr` SUBST_ALL_TAC)) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THEN
  MP_TAC(ISPEC `getAppFn leafW`(cases "kexpr")) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN(REPEAT_TCL CHOOSE_THEN ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[injectivity "sum"] THEN
  MP_TAC(ISPEC `getAppFn majDom`(cases "kexpr")) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN(REPEAT_TCL CHOOSE_THEN ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[injectivity "sum"] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;
let source_target_k53_run_theorems=["SOURCE_TARGET_K53_RUN",SOURCE_TARGET_K53_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TARGET K53 RUN VERIFIED] %s\n%!" name)source_target_k53_run_theorems;;
