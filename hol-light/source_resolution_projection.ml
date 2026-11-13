(* Source projection reduction only selects an argument of a supported
   prepared major. A miss retains the original projection name and body. *)
open Con_leche;;
open Source_resolution_iota;;
let SOURCE_PROJECTION_SELECT_RESOLVES = prove
 (`!support mode env sn i c v. source_constsResolve support c /\ source_projectionSelect mode env sn i c=SOME v ==>
   source_constsResolve support v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROJECTION_SELECT] THEN
  STRUCT_CASES_TAC(ISPEC `Env_findProj env sn i`(cases "option")) THEN REWRITE_TAC[distinctness "option"] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn c`(cases "kexpr")) THEN REWRITE_TAC[distinctness "option";LET_DEF;LET_END_DEF] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option";injectivity "option"]) THEN
  STRIP_TAC THEN ASM_MESON_TAC[SOURCE_RESOLVE_ARGS;SOURCE_RESOLVE_NTH]);;
let SOURCE_REDUCE_PROJECTION_RESOLVES = prove
 (`!support env r mode d sn i c v. source_resolutionCalls support env r /\ source_constsResolve support c /\
   source_reduceProjCore mode r env d sn i c=INR(SOME v) ==> source_constsResolve support v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROJECTION_SELECT_REFERENCE;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  STRIP_TAC THEN ASM_MESON_TAC[SOURCE_PROJECTION_LITERAL_RESOLVES;SOURCE_PROJECTION_SELECT_RESOLVES]);;
let SOURCE_CORE_PROJECTION_INPUT_RESOLVES = prove
 (`!support env r cheap d pe c. source_resolutionCalls support env r /\ source_constsResolve support pe /\
   (if cheap then source_call_whnfcore r T env d pe else source_call_whnf r env d pe)=INR c ==>
   source_constsResolve support c`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS]);;
let SOURCE_CORE_PROJECTION_RESOLVES = prove
 (`!support env r mode cheap d sn i pe v. source_resolutionCalls support env r /\ source_constsResolve support(EProj sn i pe) /\
   source_whnfCoreBody mode r env cheap d(EProj sn i pe)=INR v ==> source_constsResolve support v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WHNF_CORE_BODY;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `source_constsResolve support c` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CORE_PROJECTION_INPUT_RESOLVES;SOURCE_CONSTS_RESOLVE];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `step:kexpr option`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `out:kexpr` SUBST_ALL_TAC)(ISPEC `step:kexpr option`(cases "option")) THEN
  REWRITE_TAC[injectivity "sum"] THEN
  ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS;SOURCE_REDUCE_PROJECTION_RESOLVES]);;
let source_resolution_projection_theorems=[
 "SOURCE_PROJECTION_SELECT_RESOLVES",SOURCE_PROJECTION_SELECT_RESOLVES;
 "SOURCE_REDUCE_PROJECTION_RESOLVES",SOURCE_REDUCE_PROJECTION_RESOLVES;
 "SOURCE_CORE_PROJECTION_INPUT_RESOLVES",SOURCE_CORE_PROJECTION_INPUT_RESOLVES;
 "SOURCE_CORE_PROJECTION_RESOLVES",SOURCE_CORE_PROJECTION_RESOLVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION PROJECTION VERIFIED] %s\n%!" name)source_resolution_projection_theorems;;
