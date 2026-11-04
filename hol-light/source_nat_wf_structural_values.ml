(* Ground structural dependencies of the WF clauses, derived from accepted
   structural certificates and the exact native output expressions. *)
open Con_leche;;
open Source_native;;
open Source_nat_recurrence;;
open Source_nat_ground_context;;
open Source_nat_ground_result;;
let source_wf_structural_result_tac op out =
 REPEAT GEN_TAC THEN STRIP_TAC THEN
 MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`\i:num. st_empty S`;
   op;`a:num`;`b:num`;out] SOURCE_NAT_CERTIFIED_RESULT) THEN
 ASM_REWRITE_TAC(SOURCE_NAT_OP_NAMES::SOURCE_NAT_BINARY_NAMES::SOURCE_NAT_OP_RESULT::MEM::source_native_name_rewrites) THEN
 REWRITE_TAC[el 4(CONJUNCTS interp); SOURCE_NAT_CONSTANT_READING; SOURCE_NAT_LITERAL_READING; SOURCE_NAT_OP2; SOURCE_NAT_OP1] THEN
 RULE_ASSUM_TAC(REWRITE_RULE source_native_name_rewrites) THEN REWRITE_TAC source_native_name_rewrites THEN MESON_TAC[];;
let SOURCE_WF_VALUE_ADD = prove
 (`!S cval env phi a b. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\ source_natOpStored env source_natAddName ==>
   source_natOp2(st_app S)(source_natValue S cval env phi)source_natAddName(source_natNumber S cval phi a)(source_natNumber S cval phi b)=
   source_natNumber S cval phi(a+b)`,
  source_wf_structural_result_tac `source_natAddName` `ELit(LitNat(a+b))`);;
let SOURCE_WF_VALUE_SUB = prove
 (`!S cval env phi a b. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\ source_natOpStored env source_natSubName ==>
   source_natOp2(st_app S)(source_natValue S cval env phi)source_natSubName(source_natNumber S cval phi a)(source_natNumber S cval phi b)=
   source_natNumber S cval phi(a-b)`,
  source_wf_structural_result_tac `source_natSubName` `ELit(LitNat(a-b))`);;
let SOURCE_WF_VALUE_MUL = prove
 (`!S cval env phi a b. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\ source_natOpStored env source_natMulName ==>
   source_natOp2(st_app S)(source_natValue S cval env phi)source_natMulName(source_natNumber S cval phi a)(source_natNumber S cval phi b)=
   source_natNumber S cval phi(a*b)`,
  source_wf_structural_result_tac `source_natMulName` `ELit(LitNat(a*b))`);;
let SOURCE_WF_VALUE_BLE = prove
 (`!S cval env phi a b. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\ source_natOpStored env source_natBleName ==>
   source_natOp2(st_app S)(source_natValue S cval env phi)source_natBleName(source_natNumber S cval phi a)(source_natNumber S cval phi b)=
   source_natValue S cval env phi(if a<=b then source_boolTrueName else source_boolFalseName)`,
  source_wf_structural_result_tac `source_natBleName` `EConst(if a<=b then source_boolTrueName else source_boolFalseName)[]`);;
let source_nat_wf_structural_values_theorems = [
 "SOURCE_WF_VALUE_ADD",SOURCE_WF_VALUE_ADD;
 "SOURCE_WF_VALUE_SUB",SOURCE_WF_VALUE_SUB;
 "SOURCE_WF_VALUE_MUL",SOURCE_WF_VALUE_MUL;
 "SOURCE_WF_VALUE_BLE",SOURCE_WF_VALUE_BLE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF STRUCTURAL VALUES VERIFIED] %s\n%!" name) source_nat_wf_structural_values_theorems;;
