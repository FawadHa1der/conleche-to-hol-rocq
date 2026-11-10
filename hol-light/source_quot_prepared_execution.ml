(* Exact Quot.lift execution with an arbitrary original major. *)
open Con_leche;;
open Source_iota_facts;;
open Source_quot_execution;;
open Source_quot_prepared_fire;;
let SOURCE_QUOT_LIFT_RULE_METADATA = prove
 (`rr_ctor source_quotLiftRule=quotMkName /\ rr_ctorParams source_quotLiftRule=2 /\
   rr_nfields source_quotLiftRule=1 /\ rr_rhs source_quotLiftRule=source_quotLiftRhs /\
   ALL(\rl. ~rr_eta rl)[source_quotLiftRule]`,
  REWRITE_TAC[SOURCE_QUOT_LIFT_RHS;SOURCE_QUOT_LIFT_RULE;q_liftRaw;HD;rr_ctor;rr_ctorParams;rr_nfields;rr_eta;ALL]);;
let SOURCE_QUOT_LIFT_MAJOR_DECOMPOSE = prove
 (`!mode calls env d u v A R D f h major. Env_find env quotLiftName=SOME q_liftRaw ==>
   source_runIota mode calls env d(mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;major])=
   source_bind(source_prepareMajor mode calls env d quotLiftName[source_quotLiftRule]major)
     (\prepared. source_iotaPrepared mode calls env d(toConstantVal q_liftRaw)5 5[source_quotLiftRule][u;v][A;R;D;f;h;major]prepared)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_RUN_IOTA;SOURCE_IOTA_REC;mkAppN;getAppFn;getAppArgs;q_liftRaw;SOURCE_QUOT_LIFT_RULE;HD;
    toConstantVal;cv_lparams;cv_type;q_liftType;SOURCE_PEEL_PIS;LENGTH;APPEND;LET_DEF;LET_END_DEF] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[(num_CONV `6`);(num_CONV `5`);(num_CONV `4`);(num_CONV `3`);(num_CONV `2`);ONE;
    SOURCE_PEEL_PIS;Source_list_inst.SOURCE_NTH;distinctness "option"] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;
let SOURCE_EXPR_LIST_LENGTH_THREE = prove
 (`!xs:kexpr list. LENGTH xs=3 <=> ?a b c. xs=[a;b;c]`,
  REWRITE_TAC[num_CONV `3`;num_CONV `2`;ONE;LENGTH_EQ_CONS;LENGTH_EQ_NIL] THEN MESON_TAC[]);;
let SOURCE_QUOT_LIFT_PREPARED_SHAPE = prove
 (`!mode calls env d u v A R D f h major prepared out. Env_find env quotMkName=SOME q_mkRaw /\
   source_iotaPrepared mode calls env d(toConstantVal q_liftRaw)5 5[source_quotLiftRule][u;v][A;R;D;f;h;major]prepared=INR(SOME out) ==>
   ?us A' R' a. prepared=mkAppN(EConst quotMkName us)[A';R';a] /\
    source_fireCheck mode calls env d(toConstantVal q_liftRaw)5 5 source_quotLiftRule(toConstantVal q_mkRaw)
     [u;v]us[A;R;D;f;h;major][A';R';a]=INR T /\
    out=mkAppN(source_instantiateLevels[uParamName;vParamName][u;v]source_quotLiftRhs)[A;R;D;f;h;a]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IOTA_PREPARED_SUCCESS] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`[source_quotLiftRule]`;`cj:kname`;`rl:rec_rule`]SOURCE_SELECTED_RULE_STORED) THEN
  ASM_REWRITE_TAC[MEM] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  UNDISCH_TAC `rl=source_quotLiftRule` THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `cj=quotMkName` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[SOURCE_QUOT_LIFT_RULE_METADATA];ALL_TAC] THEN
  UNDISCH_TAC `Env_find env quotMkName=SOME(CICtor cvj np nf)` THEN
  ASM_REWRITE_TAC[q_mkRaw;injectivity "option";injectivity "constant_info"] THEN
  DISCH_THEN(fun th->MAP_EVERY(SUBST_ALL_TAC o SYM)(CONJUNCTS th)) THEN
  SUBGOAL_THEN `LENGTH(getAppArgs prepared)=3` MP_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_QUOT_LIFT_RULE_METADATA]) THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_EXPR_LIST_LENGTH_THREE] THEN
  DISCH_THEN(X_CHOOSE_THEN `A':kexpr`(X_CHOOSE_THEN `R':kexpr`(X_CHOOSE_THEN `a:kexpr` ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`usj:klevel list`;`A':kexpr`;`R':kexpr`;`a:kexpr`] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `prepared:kexpr`MKAPPN_GETAPP) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[q_liftRaw;q_mkRaw;toConstantVal;cv_lparams;SOURCE_QUOT_LIFT_RULE_METADATA;
    num_CONV `5`;num_CONV `4`;num_CONV `3`;num_CONV `2`;ONE;rule_take;rule_drop;APPEND] THEN CONV_TAC NUM_REDUCE_CONV THEN
  RULE_ASSUM_TAC(REWRITE_RULE[q_liftRaw;toConstantVal]) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_quot_prepared_execution_theorems = [
 "SOURCE_QUOT_LIFT_RULE_METADATA",SOURCE_QUOT_LIFT_RULE_METADATA;
 "SOURCE_QUOT_LIFT_MAJOR_DECOMPOSE",SOURCE_QUOT_LIFT_MAJOR_DECOMPOSE;
 "SOURCE_EXPR_LIST_LENGTH_THREE",SOURCE_EXPR_LIST_LENGTH_THREE;
 "SOURCE_QUOT_LIFT_PREPARED_SHAPE",SOURCE_QUOT_LIFT_PREPARED_SHAPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE QUOT PREPARED EXECUTION VERIFIED] %s\n%!" name)source_quot_prepared_execution_theorems;;
