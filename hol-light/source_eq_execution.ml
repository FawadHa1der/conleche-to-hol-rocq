(* Successful Eq.rec execution discards the prepared proof major. The K
   rule has zero fields, so the stored RHS receives only the old prefix. *)
open Con_leche;;
open Source_list_inst;;
open Source_inference;;
open Source_lambda;;
open Source_iota;;
open Source_iota_facts;;
open Source_major;;
open Plain_rule;;
let SOURCE_EQ_RULE = new_definition
 `source_eqRule=HD(match e_recRaw with CIRec cv mI rP rules -> rules | _ -> [])`;;
let SOURCE_EQ_RHS = new_definition `source_eqRhs=rr_rhs source_eqRule`;;
let SOURCE_RULE_DROP_LENGTH = prove
 (`!xs:kexpr list. rule_drop(LENGTH xs)xs=[]`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH;rule_drop]);;
let SOURCE_ZERO_FIELD_RULE_OUTPUT = prove
 (`!mode r env d cv mI rP rule us args major out. rr_nfields rule=0 /\
   source_iotaPrepared mode r env d cv mI rP [rule] us args major=INR(SOME out) ==>
   out=mkAppN(source_instantiateLevels(cv_lparams cv)us(rr_rhs rule))(rule_take rP args)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IOTA_PREPARED_SUCCESS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rl:rec_rule=rule` SUBST_ALL_TAC THENL
   [MP_TAC(SPECL[`[rule:rec_rule]`;`cj:kname`;`rl:rec_rule`]SOURCE_SELECTED_RULE_STORED) THEN
    ASM_REWRITE_TAC[MEM] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `rule_drop(rr_ctorParams rule)(getAppArgs major)=[]` ASSUME_TAC THENL
   [SUBGOAL_THEN `rr_ctorParams rule=LENGTH(getAppArgs major)` SUBST1_TAC THENL
     [ASM_MESON_TAC[ADD_CLAUSES];REWRITE_TAC[SOURCE_RULE_DROP_LENGTH]];
    ASM_REWRITE_TAC[APPEND_NIL]]);;
let SOURCE_EQ_RUN_DECOMPOSE = prove
 (`!mode r env d u v A a motive minor b major. Env_find env eqRecName=SOME e_recRaw ==>
   source_runIota mode r env d(mkAppN(EConst eqRecName[v;u])[A;a;motive;minor;b;major])=
   source_bind(source_prepareMajor mode r env d eqRecName[source_eqRule]major)
    (\prepared. source_iotaPrepared mode r env d(toConstantVal e_recRaw)5 4[source_eqRule][v;u]
       [A;a;motive;minor;b;major]prepared)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_RUN_IOTA;SOURCE_IOTA_REC;mkAppN;getAppFn;getAppArgs;e_recRaw;
    SOURCE_EQ_RULE;toConstantVal;cv_lparams;cv_type;e_recType;SOURCE_PEEL_PIS;HD;LENGTH;APPEND;LET_DEF;LET_END_DEF] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[(num_CONV `6`);(num_CONV `5`);(num_CONV `4`);(num_CONV `3`);(num_CONV `2`);ONE;
    SOURCE_PEEL_PIS;Source_list_inst.SOURCE_NTH;distinctness "option"] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;
let SOURCE_EQ_RUN_OUTPUT = prove
 (`!mode r env d u v A a motive minor b major out. Env_find env eqRecName=SOME e_recRaw /\
   source_runIota mode r env d(mkAppN(EConst eqRecName[v;u])[A;a;motive;minor;b;major])=INR(SOME out) ==>
   out=mkAppN(source_instantiateLevels[u1ParamName;uParamName][v;u]source_eqRhs)[A;a;motive;minor]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_runIota mode r env d(mkAppN(EConst eqRecName[v;u])[A;a;motive;minor;b;major])=INR(SOME out)` THEN
  ASM_SIMP_TAC[SOURCE_EQ_RUN_DECOMPOSE;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `prepared:kexpr` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`mode:source_mode`;`r:source_calls`;`env:kenv`;`d:num`;`toConstantVal e_recRaw`;`5`;`4`;
    `source_eqRule`;`[v:klevel;u]`;`[A:kexpr;a;motive;minor;b;major]`;`prepared:kexpr`;`out:kexpr`]SOURCE_ZERO_FIELD_RULE_OUTPUT) THEN
  ASM_REWRITE_TAC[SOURCE_EQ_RHS;SOURCE_EQ_RULE;e_recRaw;HD;rr_nfields;toConstantVal;cv_lparams;
    (num_CONV `4`);(num_CONV `3`);(num_CONV `2`);ONE;rule_take]);;
let source_eq_execution_theorems = [
 "SOURCE_RULE_DROP_LENGTH",SOURCE_RULE_DROP_LENGTH;
 "SOURCE_ZERO_FIELD_RULE_OUTPUT",SOURCE_ZERO_FIELD_RULE_OUTPUT;
 "SOURCE_EQ_RUN_DECOMPOSE",SOURCE_EQ_RUN_DECOMPOSE;
 "SOURCE_EQ_RUN_OUTPUT",SOURCE_EQ_RUN_OUTPUT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE EQ EXECUTION VERIFIED] %s\n%!" name)source_eq_execution_theorems;;
