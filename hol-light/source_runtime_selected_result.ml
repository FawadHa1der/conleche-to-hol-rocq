(* A successful dispatcher and its exact preparation/rule lookup determine
   the returned syntax; no result expression is supplied as a premise. *)
open Con_leche;;
open Source_rec_dispatch;;
let SOURCE_RUNTIME_SELECTED_RESULT = prove
 (`!mode calls env d e result n us rcv mI rp rules prepared cn cus rl.
   Env_find env n=SOME(CIRec rcv mI rp rules) /\ getAppFn e=EConst n us /\
   source_runIota mode calls env d e=INR(SOME result) /\
   source_prepareMajor mode calls env d n rules(source_nth mI(getAppArgs e))=INR prepared /\
   getAppFn prepared=EConst cn cus /\ source_findRecRule rules cn=SOME rl ==>
   LENGTH us=LENGTH(cv_lparams rcv) /\ LENGTH(getAppArgs e)=mI+1 /\ MEM rl rules /\
   result=mkAppN(source_instantiateLevels(cv_lparams rcv)us(rr_rhs rl))
    (APPEND(rule_take rp(getAppArgs e))(rule_drop(rr_ctorParams rl)(getAppArgs prepared)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`mode:source_mode`;`calls:source_calls`;`env:kenv`;`d:num`;`e:kexpr`;`result:kexpr`;
    `n:kname`;`us:klevel list`;`rcv:constant_val`;`mI:num`;`rp:num`;`rules:rec_rule list`]
    SOURCE_STORED_RECURSOR_RUN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `prepared0:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `prepared0:kexpr=prepared` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "sum"];ALL_TAC] THEN
  UNDISCH_TAC `source_iotaPrepared mode calls env d rcv mI rp rules us(getAppArgs e)prepared=INR(SOME result)` THEN
  REWRITE_TAC[SOURCE_IOTA_PREPARED_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `cn0:kname`(X_CHOOSE_THEN `cus0:klevel list`(X_CHOOSE_THEN `cv:constant_val`
    (X_CHOOSE_THEN `np:num`(X_CHOOSE_THEN `nf:num`(X_CHOOSE_THEN `rl0:rec_rule` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `cn0:kname=cn` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "kexpr"];ALL_TAC] THEN
  SUBGOAL_THEN `rl0:rec_rule=rl` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_MESON_TAC[SOURCE_SELECTED_RULE_STORED]);;
let source_runtime_selected_result_theorems=["SOURCE_RUNTIME_SELECTED_RESULT",SOURCE_RUNTIME_SELECTED_RESULT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RUNTIME SELECTED RESULT VERIFIED] %s\n%!" name)source_runtime_selected_result_theorems;;
