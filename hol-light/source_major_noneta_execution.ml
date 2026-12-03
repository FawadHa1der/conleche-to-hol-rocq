(* The actual K and And typed branches either preserve the major or
   return the result of their exact checked-fabrication callback. *)
open Con_leche;;
open Source_major_branches;;
open Source_lambda;;
open Source_identity_unwrap;;
let SOURCE_MAJOR_NONETA_TYPED_RUN = prove
 (`!mode calls env d branch rl cvj cnP tn former caps major out.
   ~(branch=SourceMajorEta) /\
   source_majorTyped mode calls env d branch rl cvj cnP tn former caps major=INR out ==>
   out=major \/ ?tm fab. source_checkedFabrication mode calls env d tm major fab=INR out`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `branch:source_major_branch`(cases "source_major_branch")) THEN
  REWRITE_TAC[distinctness "source_major_branch"] THEN
  REWRITE_TAC[SOURCE_MAJOR_TYPED;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `ty:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `tm:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  REWRITE_TAC[SOURCE_MAJOR_AFTER] THEN
  (source_identity_match_case_tac THEN ASM_REWRITE_TAC[injectivity "sum"]) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;injectivity "sum"]) THEN
  DISCH_THEN(fun th ->
    let head,args=strip_comb(lhs(concl th)) in
    if is_const head && fst(dest_const head)="source_checkedFabrication" then
      DISJ2_TAC THEN MAP_EVERY EXISTS_TAC[List.nth args 4;List.nth args 6] THEN ACCEPT_TAC th
    else MESON_TAC[th]));;
let source_major_noneta_execution_theorems=[
 "SOURCE_MAJOR_NONETA_TYPED_RUN",SOURCE_MAJOR_NONETA_TYPED_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE MAJOR NONETA EXECUTION VERIFIED] %s\n%!" name)source_major_noneta_execution_theorems;;
