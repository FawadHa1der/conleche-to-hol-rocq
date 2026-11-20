(* Exact pairwise evidence retained by the executed recursive-class
   parameter comparison, including its direct-syntax equality branch. *)
open Con_leche;;
open Source_target_params;;
let SOURCE_TARGET_PARAMETER_CHECK = new_definition
 `source_targetParameterCheck r env d absM pfvs a b <=>
   source_bvarBound a=0 /\ source_bvarBound b=0 /\
   source_fvarRange a<=LENGTH pfvs /\ source_fvarRange b<=LENGTH pfvs /\
   (absM(source_targetCanonParams pfvs a)=absM(source_targetCanonParams pfvs b) \/
    ?ta tb. source_call_infer r env d(absM(source_targetCanonParams pfvs a))=INR ta /\
     source_call_infer r env d(absM(source_targetCanonParams pfvs b))=INR tb /\
     source_call_defeq r env d(absM(source_targetCanonParams pfvs a))(absM(source_targetCanonParams pfvs b))=INR T)`;;
let SOURCE_TARGET_PARAMS_CHECKS = prove
 (`!xs r env d absM pfvs ys. source_targetParamsDefEq r env d absM pfvs xs ys=INR T ==>
   ALL2(source_targetParameterCheck r env d absM pfvs)xs ys`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_TARGET_PARAMS_DEFEQ;injectivity "sum"] THEN MESON_TAC[ALL2];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:kexpr list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_TARGET_PARAMS_DEFEQ;injectivity "sum";ALL2] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF]) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_BOOL_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOURCE_TARGET_PARAMETER_CHECK] THEN ASM_MESON_TAC[]);;
let SOURCE_TARGET_CLASS_CHECKS = prove
 (`!r env p tys pfvs us xs ls ys.
   source_targetClassMatch r env p tys pfvs us xs ls ys=INR T ==>
   uc_equivList us ls=SOME T /\
   ALL2(source_targetParameterCheck r env(LENGTH pfvs+LENGTH tys)
     (source_targetAbs(source_memberNames p)(MAP LParam(source_blockLps p))(source_targetHoles tys(LENGTH pfvs)))pfvs)xs ys`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TARGET_CLASS_MATCH] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[injectivity "sum"] THEN MATCH_ACCEPT_TAC SOURCE_TARGET_PARAMS_CHECKS);;
let source_target_parameter_runs_theorems=[
 "SOURCE_TARGET_PARAMS_CHECKS",SOURCE_TARGET_PARAMS_CHECKS;
 "SOURCE_TARGET_CLASS_CHECKS",SOURCE_TARGET_CLASS_CHECKS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TARGET PARAMETER RUNS VERIFIED] %s\n%!" name)source_target_parameter_runs_theorems;;
