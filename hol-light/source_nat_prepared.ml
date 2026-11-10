(* Actual Nat iota execution after arbitrary major preparation. Constructor
   universe lists are retained: the source firing path adds no arity test. *)
open Con_leche;;
open Source_inference;;
open Source_iota;;
open Source_iota_facts;;
open Source_major;;
open Nat_iota;;
let SOURCE_NAT_ZERO_RULE = new_definition `source_natZeroRule=HD nat_storedRules`;;
let SOURCE_NAT_SUCC_RULE = new_definition `source_natSuccRule=HD(TL nat_storedRules)`;;
let SOURCE_NAT_RULE_METADATA = prove
 (`nat_storedRules=[source_natZeroRule;source_natSuccRule] /\
   rr_ctor source_natZeroRule=natZeroName /\ rr_ctor source_natSuccRule=natSuccName /\
   rr_ctorParams source_natZeroRule=0 /\ rr_ctorParams source_natSuccRule=0 /\
   rr_nfields source_natZeroRule=0 /\ rr_nfields source_natSuccRule=1 /\
   rr_rhs source_natZeroRule=nat_zeroRhs /\ rr_rhs source_natSuccRule=nat_succRhs /\
   ALL(\rl. ~rr_eta rl)nat_storedRules`,
  REWRITE_TAC[SOURCE_NAT_ZERO_RULE;SOURCE_NAT_SUCC_RULE;nat_storedRules;n_recRaw;HD;TL;
    nat_zeroRhs;nat_succRhs;rr_ctor;rr_ctorParams;rr_nfields;rr_rhs;rr_eta;MK_rec_rule;ALL]);;
let SOURCE_NAT_RUN_DECOMPOSE = prove
 (`!mode calls env d l m z s major. Env_find env natRecName=SOME n_recRaw ==>
   source_runIota mode calls env d(mkAppN(EConst natRecName[l])[m;z;s;major])=
   source_bind(source_prepareMajor mode calls env d natRecName nat_storedRules major)
     (\prepared. source_iotaPrepared mode calls env d(toConstantVal n_recRaw)3 3 nat_storedRules[l][m;z;s;major]prepared)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_RUN_IOTA;SOURCE_IOTA_REC;mkAppN;getAppFn;getAppArgs;n_recRaw;nat_storedRules;
    toConstantVal;cv_lparams;cv_type;n_recType;SOURCE_PEEL_PIS;LENGTH;APPEND;LET_DEF;LET_END_DEF] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[num_CONV `4`;num_CONV `3`;num_CONV `2`;ONE;SOURCE_PEEL_PIS;Source_list_inst.SOURCE_NTH;
    distinctness "option"] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;
let SOURCE_EXPR_SINGLE_ARG = prove
 (`!e c us. getAppFn e=EConst c us /\ LENGTH(getAppArgs e)=1 ==>
   ?n. e=EApp(EConst c us)n /\ getAppArgs e=[n]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `getAppArgs e`(cases "list")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `n:kexpr`(X_CHOOSE_THEN `ns:kexpr list` ASSUME_TAC))) THENL
   [ASM_MESON_TAC[LENGTH;ONE;NOT_SUC];ALL_TAC] THEN
  SUBGOAL_THEN `ns:kexpr list=[]` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[LENGTH;ONE;SUC_INJ;LENGTH_EQ_NIL];ALL_TAC] THEN
  EXISTS_TAC `n:kexpr` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `e:kexpr`MKAPPN_GETAPP) THEN ASM_REWRITE_TAC[mkAppN] THEN MESON_TAC[]);;
let SOURCE_NAT_PREPARED_OUTPUT = prove
 (`!mode calls env d l m z s oldMajor major out. Env_find env natZeroName=SOME n_zeroRaw /\
   Env_find env natSuccName=SOME n_succRaw /\
   source_iotaPrepared mode calls env d(toConstantVal n_recRaw)3 3 nat_storedRules[l][m;z;s;oldMajor]major=INR(SOME out) ==>
   (?us. major=EConst natZeroName us /\ out=mkAppN(source_instantiateLevels[uParamName][l]nat_zeroRhs)[m;z;s]) \/
   (?us n. major=EApp(EConst natSuccName us)n /\ out=mkAppN(source_instantiateLevels[uParamName][l]nat_succRhs)[m;z;s;n])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IOTA_PREPARED_SUCCESS] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`nat_storedRules`;`cj:kname`;`rl:rec_rule`]SOURCE_SELECTED_RULE_STORED) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[CONJUNCT1 SOURCE_NAT_RULE_METADATA;MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th -> if is_disj(concl th) then DISJ_CASES_THEN SUBST_ALL_TAC th else failwith "rule alternatives") THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM nat_zeroRhs;GSYM nat_succRhs;SOURCE_NAT_RULE_METADATA;ADD_CLAUSES;
    n_recRaw;toConstantVal;cv_lparams;num_CONV `3`;num_CONV `2`;ONE;rule_take;rule_drop]) THENL
   [SUBGOAL_THEN `getAppArgs major=[]` ASSUME_TAC THENL [ASM_MESON_TAC[LENGTH_EQ_NIL];ALL_TAC] THEN
    DISJ1_TAC THEN EXISTS_TAC `usj:klevel list` THEN ASM_REWRITE_TAC[APPEND] THEN
    MP_TAC(SPEC `major:kexpr`MKAPPN_GETAPP) THEN
    ASM_REWRITE_TAC[mkAppN;n_recRaw;toConstantVal;cv_lparams;SOURCE_NAT_RULE_METADATA;
      num_CONV `3`;num_CONV `2`;ONE;rule_take;rule_drop;APPEND] THEN MESON_TAC[];
    MP_TAC(SPECL[`major:kexpr`;`natSuccName`;`usj:klevel list`]SOURCE_EXPR_SINGLE_ARG) THEN
    ASM_REWRITE_TAC[ONE] THEN DISCH_THEN(X_CHOOSE_THEN `n:kexpr` STRIP_ASSUME_TAC) THEN
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC[`usj:klevel list`;`n:kexpr`] THEN ASM_REWRITE_TAC[APPEND;n_recRaw;toConstantVal;cv_lparams;SOURCE_NAT_RULE_METADATA;
      num_CONV `3`;num_CONV `2`;ONE;rule_take;rule_drop]]);;
let SOURCE_NAT_RUN_PREPARED = prove
 (`!mode calls env d l m z s major out. Env_find env natZeroName=SOME n_zeroRaw /\
   Env_find env natSuccName=SOME n_succRaw /\ Env_find env natRecName=SOME n_recRaw /\
   source_runIota mode calls env d(mkAppN(EConst natRecName[l])[m;z;s;major])=INR(SOME out) ==>
   ?prepared. source_prepareMajor mode calls env d natRecName nat_storedRules major=INR prepared /\
    ((?us. prepared=EConst natZeroName us /\ out=mkAppN(source_instantiateLevels[uParamName][l]nat_zeroRhs)[m;z;s]) \/
     (?us n. prepared=EApp(EConst natSuccName us)n /\ out=mkAppN(source_instantiateLevels[uParamName][l]nat_succRhs)[m;z;s;n]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_runIota mode calls env d(mkAppN(EConst natRecName[l])[m;z;s;major])=INR(SOME out)` THEN
  ASM_SIMP_TAC[SOURCE_NAT_RUN_DECOMPOSE;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `prepared:kexpr` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `prepared:kexpr` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_NAT_PREPARED_OUTPUT THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`calls:source_calls`;`env:kenv`;`d:num`;`major:kexpr`] THEN ASM_REWRITE_TAC[]);;
let source_nat_prepared_theorems = [
 "SOURCE_NAT_RULE_METADATA",SOURCE_NAT_RULE_METADATA;
 "SOURCE_NAT_RUN_DECOMPOSE",SOURCE_NAT_RUN_DECOMPOSE;
 "SOURCE_EXPR_SINGLE_ARG",SOURCE_EXPR_SINGLE_ARG;
 "SOURCE_NAT_PREPARED_OUTPUT",SOURCE_NAT_PREPARED_OUTPUT;
 "SOURCE_NAT_RUN_PREPARED",SOURCE_NAT_RUN_PREPARED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NAT PREPARED VERIFIED] %s\n%!" name)source_nat_prepared_theorems;;
