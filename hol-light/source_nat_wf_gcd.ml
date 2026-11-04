(* The pinned first-operand Euclidean certificate determines the actual
   bounded native GCD evaluator, via the checked modulo dependency. *)
open Con_leche;;
open Source_syntax;;
open Source_native;;
open Source_nat_recurrence;;
open Source_nat_ground_context;;
open Source_nat_wf_arithmetic;;
open Source_nat_wf_structural_values;;
open Source_nat_wf_value_clauses;;
open Source_nat_wf_ground_context;;
open Source_nat_wf_divmod_clauses;;
open Source_nat_wf_divmod;;
let source_wf_numeric_tac op n k =
 MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;op] SOURCE_WF_GROUND_PINS) THEN
 ASM_REWRITE_TAC[SOURCE_NAT_WF_NAMES; MEM] THEN STRIP_TAC THEN
 RULE_ASSUM_TAC(REWRITE_RULE(SOURCE_NAT_OP_DEPS::ALL::source_native_name_rewrites)) THEN
 SUBGOAL_THEN `source_natValue S cval env phi natZeroName=source_natNumber S cval phi 0 /\
   (!j. source_natOp1(st_app S)(source_natValue S cval env phi)natSuccName(source_natNumber S cval phi j)=source_natNumber S cval phi(SUC j))`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NAT_VALUE_ZERO; SOURCE_NAT_VALUE_SUCC]; ALL_TAC] THEN
 MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;op;n;k] SOURCE_WF_GROUND_CLAUSES) THEN
 REWRITE_TAC(SOURCE_NAT_WF_NAMES::MEM::source_native_name_rewrites) THEN ASM_REWRITE_TAC[] THEN
 REWRITE_TAC(SOURCE_WF_STATEMENTS::LET_DEF::LET_END_DEF::ALL::FST::SND::SOURCE_NAT_AP1::SOURCE_NAT_AP2::SOURCE_NAT_EQ::
   SOURCE_WF_VALUE_EQUATION::SOURCE_READ_AT::SOURCE_CLOSEN::source_native_name_rewrites) THEN CONV_TAC NUM_REDUCE_CONV THEN
 REWRITE_TAC[el 0(CONJUNCTS interp);el 4(CONJUNCTS interp);SOURCE_NAT_CONSTANT_READING;num_CONV `1`;vpush] THEN
 RULE_ASSUM_TAC(REWRITE_RULE(SOURCE_NAT_OP2::SOURCE_NAT_OP1::source_native_name_rewrites)) THEN
 REWRITE_TAC(SOURCE_NAT_OP2::SOURCE_NAT_OP1::source_native_name_rewrites) THEN
 ASM_SIMP_TAC((GSYM ONE)::LE_1::LE_0::SUB_0::List.map(REWRITE_RULE(SOURCE_NAT_OP2::SOURCE_NAT_OP1::source_native_name_rewrites))
   [SOURCE_WF_VALUE_ADD;SOURCE_WF_VALUE_SUB;SOURCE_WF_VALUE_MUL;SOURCE_WF_VALUE_BLE;SOURCE_WF_DIV_VALUE;SOURCE_WF_MOD_VALUE]) THEN
 CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[GSYM ONE; LE_1; LE_0; SUB_0] THEN MESON_TAC[];;
let SOURCE_WF_GCD_STEPS = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\
   source_wfCertified S cval env /\ source_natOpStored env source_natGcdName ==>
   (!a b. ~(a=0) ==>
    source_natOp2(st_app S)(source_natValue S cval env phi)source_natGcdName(source_natNumber S cval phi a)(source_natNumber S cval phi b)=
    source_natOp2(st_app S)(source_natValue S cval env phi)source_natGcdName(source_natNumber S cval phi(b MOD a))(source_natNumber S cval phi a)) /\
   (!b. source_natOp2(st_app S)(source_natValue S cval env phi)source_natGcdName(source_natNumber S cval phi 0)(source_natNumber S cval phi b)=
    source_natNumber S cval phi b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN source_wf_numeric_tac `source_natGcdName` `a:num` `b:num`;
    GEN_TAC THEN source_wf_numeric_tac `source_natGcdName` `0` `b:num`]);;
let SOURCE_WF_GCD_UNIQUE = prove
 (`!(op:num->num->V) (number:num->V). (!b. op 0 b=number b) /\
   (!a b. ~(a=0) ==> op a b=op(b MOD a)a) ==> !a b. op a b=number(source_natGcd a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN X_GEN_TAC `b:num` THEN
  ASM_CASES_TAC `a=0` THEN ASM_REWRITE_TAC[SOURCE_NAT_GCD_ZERO_LEFT] THEN
  SUBGOAL_THEN `b MOD a<a` ASSUME_TAC THENL [ASM_REWRITE_TAC[MOD_LT_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `(op:num->num->V)(b MOD a)a=number(source_natGcd(b MOD a)a)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ASM_SIMP_TAC[SOURCE_NAT_GCD_FIRST_STEP]]);;
let SOURCE_WF_GCD_VALUE = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\ source_wfCertified S cval env /\
   source_natOpStored env source_natGcdName ==> !a b.
   source_natOp2(st_app S)(source_natValue S cval env phi)source_natGcdName(source_natNumber S cval phi a)(source_natNumber S cval phi b)=
   source_natNumber S cval phi(source_natGcd a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\a b. source_natOp2(st_app S)(source_natValue S cval env phi)source_natGcdName(source_natNumber S cval phi a)(source_natNumber S cval phi b)`;
    `source_natNumber S cval phi`] SOURCE_WF_GCD_UNIQUE) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[SOURCE_WF_GCD_STEPS]);;
let source_nat_wf_gcd_theorems = [
 "SOURCE_WF_GCD_STEPS",SOURCE_WF_GCD_STEPS;
 "SOURCE_WF_GCD_UNIQUE",SOURCE_WF_GCD_UNIQUE;
 "SOURCE_WF_GCD_VALUE",SOURCE_WF_GCD_VALUE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF GCD VERIFIED] %s\n%!" name) source_nat_wf_gcd_theorems;;
