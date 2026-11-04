(* The actual accepted division/modulo certificates give the numeric
   characteristic clauses, using their checked subtraction and Bool tests. *)
open Con_leche;;
open Source_syntax;;
open Source_native;;
open Source_nat_recurrence;;
open Source_nat_ground_context;;
open Source_nat_wf_structural_values;;
open Source_nat_wf_value_clauses;;
open Source_nat_wf_ground_context;;
let () = Printf.printf "[WF DIVMOD] GROUND_CLAUSES\n%!";;
let SOURCE_WF_GROUND_CLAUSES = prove
 (`!S cval env phi c n k. SetTheory S /\ GradedEnvModel S env cval /\ source_wfCertified S cval env /\
   MEM c source_natWfNames /\ source_natOpStored env c ==>
   ALL(\st. ALL(source_wfValueEquation S cval env phi
     (vpush(source_natNumber S cval phi k)(vpush(source_natNumber S cval phi n)(\i. st_empty S))))(FST st) ==>
    source_wfValueEquation S cval env phi
     (vpush(source_natNumber S cval phi k)(vpush(source_natNumber S cval phi n)(\i. st_empty S)))(SND st))(source_divModCertStmts c)`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[REWRITE_RULE[GSYM ALL_MEM] SOURCE_WF_GROUND_CLAUSE]);;
let source_wf_divmod_clause_tac op n k =
 MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;op] SOURCE_WF_GROUND_PINS) THEN
 ASM_REWRITE_TAC[SOURCE_NAT_WF_NAMES; MEM] THEN STRIP_TAC THEN
 SUBGOAL_THEN `source_natOpStored env source_natSubName /\ source_natOpStored env source_natBleName` STRIP_ASSUME_TAC THENL
  [RULE_ASSUM_TAC(REWRITE_RULE(SOURCE_NAT_OP_DEPS::ALL::source_native_name_rewrites)) THEN
   REWRITE_TAC source_native_name_rewrites THEN ASM_MESON_TAC[]; ALL_TAC] THEN
 SUBGOAL_THEN `source_natValue S cval env phi natZeroName=source_natNumber S cval phi 0 /\
   (!j. source_natOp1(st_app S)(source_natValue S cval env phi)natSuccName(source_natNumber S cval phi j)=source_natNumber S cval phi(SUC j)) /\
   (!a b. source_natOp2(st_app S)(source_natValue S cval env phi)source_natSubName(source_natNumber S cval phi a)(source_natNumber S cval phi b)=source_natNumber S cval phi(a-b)) /\
   (!a b. source_natOp2(st_app S)(source_natValue S cval env phi)source_natBleName(source_natNumber S cval phi a)(source_natNumber S cval phi b)=
    source_natValue S cval env phi(if a<=b then source_boolTrueName else source_boolFalseName))` STRIP_ASSUME_TAC THENL
  [ASM_MESON_TAC[SOURCE_NAT_VALUE_ZERO; SOURCE_NAT_VALUE_SUCC; SOURCE_WF_VALUE_SUB; SOURCE_WF_VALUE_BLE]; ALL_TAC] THEN
 MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;op;n;k] SOURCE_WF_GROUND_CLAUSES) THEN
 ASM_REWRITE_TAC[SOURCE_NAT_WF_NAMES; MEM] THEN
 REWRITE_TAC(SOURCE_WF_STATEMENTS::LET_DEF::LET_END_DEF::ALL::FST::SND::SOURCE_NAT_AP1::SOURCE_NAT_AP2::SOURCE_NAT_EQ::
   SOURCE_WF_VALUE_EQUATION::SOURCE_READ_AT::SOURCE_CLOSEN::source_native_name_rewrites) THEN
 CONV_TAC NUM_REDUCE_CONV THEN
 REWRITE_TAC[el 0(CONJUNCTS interp);el 4(CONJUNCTS interp);SOURCE_NAT_CONSTANT_READING;num_CONV `1`;vpush] THEN
 RULE_ASSUM_TAC(REWRITE_RULE(SOURCE_NAT_OP2::SOURCE_NAT_OP1::source_native_name_rewrites)) THEN
 REWRITE_TAC(SOURCE_NAT_OP2::SOURCE_NAT_OP1::source_native_name_rewrites) THEN
 ASM_SIMP_TAC[GSYM ONE; LE_1] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[LE_1; LE_0; SUB_0] THEN MESON_TAC[];;
let () = Printf.printf "[WF DIVMOD] DIV_STEPS\n%!";;
let SOURCE_WF_DIV_STEPS = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\
   source_wfCertified S cval env /\ source_natOpStored env natDivName ==>
   (!a b. ~(b=0) /\ b<=a ==>
    source_natOp2(st_app S)(source_natValue S cval env phi)natDivName(source_natNumber S cval phi a)(source_natNumber S cval phi b)=
    source_natOp1(st_app S)(source_natValue S cval env phi)natSuccName
     (source_natOp2(st_app S)(source_natValue S cval env phi)natDivName(source_natNumber S cval phi(a-b))(source_natNumber S cval phi b))) /\
   (!a b. a<b ==> source_natOp2(st_app S)(source_natValue S cval env phi)natDivName(source_natNumber S cval phi a)(source_natNumber S cval phi b)=
    source_natNumber S cval phi 0) /\
   (!a. source_natOp2(st_app S)(source_natValue S cval env phi)natDivName(source_natNumber S cval phi a)(source_natNumber S cval phi 0)=
    source_natNumber S cval phi 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN source_wf_divmod_clause_tac `natDivName` `a:num` `b:num`;
    REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN `~(b<=a)` ASSUME_TAC THENL [ASM_MESON_TAC[NOT_LE]; ALL_TAC] THEN
     source_wf_divmod_clause_tac `natDivName` `a:num` `b:num`;
    GEN_TAC THEN source_wf_divmod_clause_tac `natDivName` `a:num` `0`]);;
let () = Printf.printf "[WF DIVMOD] MOD_STEPS\n%!";;
let SOURCE_WF_MOD_STEPS = prove
 (`!S cval env phi. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\
   source_wfCertified S cval env /\ source_natOpStored env natModName ==>
   (!a b. ~(b=0) /\ b<=a ==>
    source_natOp2(st_app S)(source_natValue S cval env phi)natModName(source_natNumber S cval phi a)(source_natNumber S cval phi b)=
    source_natOp2(st_app S)(source_natValue S cval env phi)natModName(source_natNumber S cval phi(a-b))(source_natNumber S cval phi b)) /\
   (!a b. a<b ==> source_natOp2(st_app S)(source_natValue S cval env phi)natModName(source_natNumber S cval phi a)(source_natNumber S cval phi b)=
    source_natNumber S cval phi a) /\
   (!a. source_natOp2(st_app S)(source_natValue S cval env phi)natModName(source_natNumber S cval phi a)(source_natNumber S cval phi 0)=
    source_natNumber S cval phi a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN source_wf_divmod_clause_tac `natModName` `a:num` `b:num`;
    REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN `~(b<=a)` ASSUME_TAC THENL [ASM_MESON_TAC[NOT_LE]; ALL_TAC] THEN
     source_wf_divmod_clause_tac `natModName` `a:num` `b:num`;
    GEN_TAC THEN source_wf_divmod_clause_tac `natModName` `a:num` `0`]);;
let source_nat_wf_divmod_clauses_theorems = [
 "SOURCE_WF_GROUND_CLAUSES",SOURCE_WF_GROUND_CLAUSES;
 "SOURCE_WF_DIV_STEPS",SOURCE_WF_DIV_STEPS;
 "SOURCE_WF_MOD_STEPS",SOURCE_WF_MOD_STEPS];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF DIVMOD CLAUSES VERIFIED] %s\n%!" name) source_nat_wf_divmod_clauses_theorems;;
