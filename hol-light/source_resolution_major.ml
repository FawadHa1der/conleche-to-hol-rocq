(* K, eta and And preparation preserves prior-environment name support.
   The metadata predicate states the exact selected constructor/eta heads;
   it is not a runtime condition or a semantic fabrication assumption. *)
open Con_leche;;
open Source_resolution_native;;
let SOURCE_FABRICATION_RESOLUTION_RESULT = prove
 (`!support mode r env d tm major fab.
   source_constsResolve support major /\ source_constsResolve support fab ==>
   source_resolutionResult support(source_checkedFabrication mode r env d tm major fab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RESOLUTION_RESULT] THEN
  X_GEN_TAC `v:kexpr` THEN REWRITE_TAC[SOURCE_CHECKED_FABRICATION] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THENL [ALL_TAC;ASM_MESON_TAC[]] THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `tfab:kexpr` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `eq:bool` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum"] THENL [ALL_TAC;ASM_MESON_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `ok:bool` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THEN ASM_MESON_TAC[]);;
let SOURCE_ETA_ARGS_RESOLVE = prove
 (`!support tn xs major nf. source_resolved support tn /\ ALL(source_constsResolve support)xs /\
   source_constsResolve support major ==> ALL(source_constsResolve support)(source_etaFabArgs tn xs major nf)`,
  REWRITE_TAC[SOURCE_ETA_FAB_ARGS;ALL_APPEND;ALL_MAP;o_DEF;SOURCE_CONSTS_RESOLVE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_REWRITE_TAC[]);;
let SOURCE_MAJOR_AFTER_RESOLUTION_RESULT = prove
 (`!support mode r env d branch rl cvj np tn cvT caps major tm.
   source_resolved support(rr_ctor rl) /\ source_resolved support tn /\
   (branch=SourceMajorEta ==> source_resolved support(caps_etaCtor caps)) /\
   source_constsResolve support major /\ source_constsResolve support tm ==>
   source_resolutionResult support(source_majorAfter mode r env d branch rl cvj np tn cvT caps major tm)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_constsResolve support)(getAppArgs tm)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RESOLVE_ARGS];ALL_TAC] THEN
  STRUCT_CASES_THEN SUBST_ALL_TAC(ISPEC `branch:source_major_branch`(cases "source_major_branch")) THEN
  REWRITE_TAC[SOURCE_MAJOR_AFTER] THEN STRUCT_CASES_TAC(ISPEC `getAppFn tm`(cases "kexpr")) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_RESOLUTION_RESULT_CASES] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_RESOLUTION_RESULT_CASES]) THEN
  ASM_REWRITE_TAC[SOURCE_RESOLUTION_RESULT_CASES] THEN
  TRY(MATCH_MP_TAC SOURCE_FABRICATION_RESOLUTION_RESULT THEN ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC SOURCE_RESOLVE_APPS THEN REWRITE_TAC[SOURCE_CONSTS_RESOLVE] THEN
  ASM_SIMP_TAC[ALL_APPEND;ALL;SOURCE_CONSTS_RESOLVE;RULE_ALL_TAKE_DROP;SOURCE_ETA_ARGS_RESOLVE] THEN
  ASM_MESON_TAC[distinctness "source_major_branch"]);;
let SOURCE_MAJOR_TYPED_RESOLUTION_RESULT = prove
 (`!support mode r env d branch rl cvj np tn cvT caps major.
   source_resolutionCalls support env r /\ source_resolved support(rr_ctor rl) /\ source_resolved support tn /\
   (branch=SourceMajorEta ==> source_resolved support(caps_etaCtor caps)) /\ source_constsResolve support major ==>
   source_resolutionResult support(source_majorTyped mode r env d branch rl cvj np tn cvT caps major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_MAJOR_TYPED;SOURCE_RESOLUTION_RESULT_BIND] THEN
  X_GEN_TAC `ty:kexpr` THEN DISCH_TAC THEN X_GEN_TAC `tm:kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_constsResolve support ty` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve support tm` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_MAJOR_AFTER_RESOLUTION_RESULT THEN ASM_REWRITE_TAC[]);;
let SOURCE_RESOLUTION_HEADS = new_definition
 `source_resolutionHeads support env rules <=> !rl cvj np nf tn us cvT caps.
   MEM rl rules /\ Env_find env(rr_ctor rl)=SOME(CICtor cvj np nf) /\
   getAppFn(source_piResult(cv_type cvj))=EConst tn us /\ Env_find env tn=SOME(CIIndAll cvT caps) ==>
   source_resolved support(rr_ctor rl) /\ source_resolved support tn /\
   (rr_eta rl ==> source_resolved support(caps_etaCtor caps))`;;
let SOURCE_MAJOR_TYPED_SELECTED_RESOLVES = prove
 (`!support mode r env d branch rl cvj np nf tn us cvT caps rules major.
   source_resolutionCalls support env r /\ source_resolutionHeads support env rules /\ MEM rl rules /\
   Env_find env(rr_ctor rl)=SOME(CICtor cvj np nf) /\
   getAppFn(source_piResult(cv_type cvj))=EConst tn us /\ Env_find env tn=SOME(CIIndAll cvT caps) /\
   (branch=SourceMajorEta ==> rr_eta rl) /\ source_constsResolve support major ==>
   source_resolutionResult support(source_majorTyped mode r env d branch rl cvj np tn cvT caps major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_MAJOR_TYPED_RESOLUTION_RESULT THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_RESOLUTION_HEADS]);;
let source_resolution_major_cases_tac : tactic = fun (asl,w as g) ->
 let tm=find_term(fun tm -> let h,args=strip_comb tm in is_const h && fst(dest_const h)="_MATCH" && length args=2)w in
 let scrutinee=hd(snd(strip_comb tm)) in
 let h,args=strip_comb scrutinee in
 let scrutinee=if is_const h && fst(dest_const h)="CONS" then List.nth args 1 else
  if is_const h && fst(dest_const h)="SOME" then hd args else scrutinee in
 let ty=type_of scrutinee in let ctor,_=dest_type ty in
 let ct=if ctor="list" then list_CASES else if ctor="option" then cases "option" else
  if ty=`:constant_info` then cases "constant_info" else if ty=`:kexpr` then cases "kexpr" else failwith "major resolution cases" in
 STRUCT_CASES_THEN(fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)(ISPEC scrutinee ct)g;;
let SOURCE_MAJOR_CONVERSION_RESULT = prove
 (`!support mode r env d c rules major. source_resolutionCalls support env r /\
   source_resolutionHeads support env rules /\ source_constsResolve support major ==>
   source_resolutionResult support(source_majorToCtor mode r env d c rules major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SOURCE_MAJOR_CONVERSION_REFERENCE;SOURCE_MAJOR_CONVERSION] THEN
  REPEAT(FIRST[COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_RESOLUTION_RESULT_CASES];
   source_resolution_major_cases_tac THEN ASM_REWRITE_TAC[SOURCE_RESOLUTION_RESULT_CASES]]) THEN
  MATCH_MP_TAC SOURCE_MAJOR_TYPED_RESOLUTION_RESULT THEN ASM_REWRITE_TAC[distinctness "source_major_branch"] THEN
  ASM_MESON_TAC[SOURCE_RESOLUTION_HEADS;MEM;distinctness "source_major_branch"]);;
let SOURCE_MAJOR_CONVERSION_RESOLVES = prove
 (`!support mode r env d c rules major v. source_resolutionCalls support env r /\
   source_resolutionHeads support env rules /\ source_constsResolve support major /\
   source_majorToCtor mode r env d c rules major=INR v ==> source_constsResolve support v`,
  MESON_TAC[SOURCE_MAJOR_CONVERSION_RESULT;SOURCE_RESOLUTION_RESULT]);;
let source_resolution_major_theorems=[
 "SOURCE_FABRICATION_RESOLUTION_RESULT",SOURCE_FABRICATION_RESOLUTION_RESULT;
 "SOURCE_ETA_ARGS_RESOLVE",SOURCE_ETA_ARGS_RESOLVE;
 "SOURCE_MAJOR_AFTER_RESOLUTION_RESULT",SOURCE_MAJOR_AFTER_RESOLUTION_RESULT;
 "SOURCE_MAJOR_TYPED_RESOLUTION_RESULT",SOURCE_MAJOR_TYPED_RESOLUTION_RESULT;
 "SOURCE_MAJOR_TYPED_SELECTED_RESOLVES",SOURCE_MAJOR_TYPED_SELECTED_RESOLVES;
 "SOURCE_MAJOR_CONVERSION_RESULT",SOURCE_MAJOR_CONVERSION_RESULT;
 "SOURCE_MAJOR_CONVERSION_RESOLVES",SOURCE_MAJOR_CONVERSION_RESOLVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION MAJOR VERIFIED] %s\n%!" name)source_resolution_major_theorems;;
