(* Accepted declaration history supplies closed stored rule syntax and
   actual preparation supplies the frame/leaf transport for any runtime
   row, including historical recursors in later environments. *)
open Con_leche;;
open Source_shift_iota_run;;
open Source_runtime_rule_shape;;
open Source_prepare_construction_sound;;
open Source_declaration_iota_scope;;
open Source_runtime_selected_result;;
open Source_rule_scope;;
open Source_rec_dispatch;;
open Source_iota_facts;;
open Source_major;;
open Source_claims;;
let SOURCE_ACCEPTED_IOTA_SHAPE = prove
 (`!S cval env phi coreMode mode limit fuel ds hcalls pins fe d e out.
   SetTheory S /\ GradedEnvModel S env cval /\ source_verifiedChecks mode /\
   source_etaBuildValues S cval env /\
   source_checkFullFold hcalls pins source_fullEmpty ds=INR fe /\ env=source_flattenEnv fe /\
   (!n. n<=limit ==> source_callsSound S cval env phi(source_pureKnot coreMode n)) /\ fuel<=limit /\
   source_frame d e /\ source_runIota mode(source_pureKnot coreMode fuel)env d e=INR(SOME out) ==>
   source_frame d out /\ source_leavesSub out e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ruleRhsScoped env` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ds:kdeclaration list`;`hcalls:source_calls`;`pins:nat_pin_set list`;`fe:source_full_env`]SOURCE_ACCEPTED_FOLD_IOTA_SCOPE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[GSYM(ASSUME `env=source_flattenEnv fe`)] THEN MESON_TAC[]];ALL_TAC] THEN
  MP_TAC(ASSUME `source_runIota mode(source_pureKnot coreMode fuel)env d e=INR(SOME out)`) THEN
  REWRITE_TAC[SOURCE_RUN_IOTA;SOURCE_IOTA_REC_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:kname`(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `cv:constant_val`
    (X_CHOOSE_THEN `mI:num`(X_CHOOSE_THEN `rp:num`(X_CHOOSE_THEN `rules:rec_rule list`
      (X_CHOOSE_THEN `prepared:kexpr` STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `source_redClaim S cval env phi d(source_nth mI(getAppArgs e))prepared` ASSUME_TAC THENL
   [MP_TAC(SPECL(List.map(vsubst[`hcalls:source_calls`,`calls:source_calls`;`c:kname`,`recName:kname`;
      `mI:num`,`mi:num`;`source_nth mI(getAppArgs e)`,`major:kexpr`;`prepared:kexpr`,`out:kexpr`])
      (fst(strip_forall(concl SOURCE_ACCEPTED_PREPARE_CONSTRUCTION))))SOURCE_ACCEPTED_PREPARE_CONSTRUCTION) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d prepared /\ source_leavesSub prepared(source_nth mI(getAppArgs e))` STRIP_ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_RED_CLAIM](ASSUME `source_redClaim S cval env phi d(source_nth mI(getAppArgs e))prepared`)) THEN
    ANTS_TAC THENL [MATCH_MP_TAC SOURCE_RECURSOR_MAJOR_FRAME THEN ASM_REWRITE_TAC[];MESON_TAC[]];ALL_TAC] THEN
  UNDISCH_TAC `source_iotaPrepared mode(source_pureKnot coreMode fuel)env d cv mI rp rules us(getAppArgs e)prepared=INR(SOME out)` THEN
  REWRITE_TAC[SOURCE_IOTA_PREPARED_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `cn:kname`(X_CHOOSE_THEN `cus:klevel list`(X_CHOOSE_THEN `ctor:constant_val`
    (X_CHOOSE_THEN `np:num`(X_CHOOSE_THEN `nf:num`(X_CHOOSE_THEN `rl:rec_rule` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `MEM(rl:rec_rule)rules` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_SELECTED_RULE_STORED];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(rr_rhs rl)=0 /\ source_bvarBound(rr_rhs rl)=0` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`c:kname`;`cv:constant_val`;`mI:num`;`rp:num`;`rules:rec_rule list`]
      (REWRITE_RULE[SOURCE_RULE_RHS_SCOPED](ASSUME `source_ruleRhsScoped env`))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[GSYM ALL_MEM]] THEN
    DISCH_THEN(MP_TAC o SPEC `rl:rec_rule`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`rr_ctorParams rl`,`np:num`;`rr_rhs rl`,`rhs:kexpr`;`cv_lparams cv`,`lps:kname list`])
    (fst(strip_forall(concl SOURCE_RUNTIME_RULE_APPLICATION_SHAPE))))SOURCE_RUNTIME_RULE_APPLICATION_SHAPE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let source_accepted_iota_shape_theorems=["SOURCE_ACCEPTED_IOTA_SHAPE",SOURCE_ACCEPTED_IOTA_SHAPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED IOTA SHAPE VERIFIED] %s\n%!" name)source_accepted_iota_shape_theorems;;
