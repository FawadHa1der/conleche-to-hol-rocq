(* Recover the typed Eq head and both operands of each actual WF statement,
   not merely its result sort, for semantic equality introduction/elimination. *)
open Con_leche;;
open Graded_kernel;;
open Source_syntax;;
open Source_nat_context;;
open Source_nat_wf_statements;;
open Source_nat_wf_statement_typing;;
let SOURCE_WF_EQUATION_TYPED = new_definition
 `source_wfEquationTyped S cval env Gamma d e <=> ?t a b. e=source_natEq(EConst t [])a b /\
   GInferSem S cval env Gamma(EConst t [])(ESort(LSucc LZero)) /\
   GInferSem S cval env Gamma(source_readAt d a)(EConst t []) /\
   GInferSem S cval env Gamma(source_readAt d b)(EConst t [])`;;
let SOURCE_WF_EQ_PARTS_INTRO = prove
 (`!S cval env Gamma d t a b.
   GInferSem S cval env Gamma(EConst t [])(ESort(LSucc LZero)) /\
   GInferSem S cval env Gamma(source_readAt d a)(EConst t []) /\
   GInferSem S cval env Gamma(source_readAt d b)(EConst t []) ==>
   source_wfEquationTyped S cval env Gamma d(source_natEq(EConst t [])a b)`,
  REWRITE_TAC[SOURCE_WF_EQUATION_TYPED] THEN MESON_TAC[]);;
let SOURCE_WF_STATEMENTS_PARTS_TYPED = prove
 (`!S cval env Gamma d c. SetTheory S /\ GradedEnvModel S env cval /\ MEM c source_natWfNames /\ source_divModEnvGuard env c /\
   ctx_lookup Gamma(d-1)=SOME(EConst natName []) /\ ctx_lookup Gamma(d-1-1)=SOME(EConst natName []) ==>
   ALL(\st. ALL(source_wfEquationTyped S cval env Gamma d)(FST st) /\
     source_wfEquationTyped S cval env Gamma d(SND st))(source_divModCertStmts c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WF_ENV_GUARD] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_monoDecl env natName(ESort(LSucc LZero)) /\ source_monoDecl env natZeroName(EConst natName []) /\
    source_monoDecl env natSuccName(EForall(EConst natName [])(EConst natName []))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_GUARD; SOURCE_NAT_GUARD_LITERAL]; ALL_TAC] THEN
  SUBGOAL_THEN `source_monoDecl env source_boolName(ESort(LSucc LZero))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_WF_BOOL_TYPE; SOURCE_WF_BLE_DEPENDENCY; GSYM ALL_MEM]; ALL_TAC] THEN
  SUBGOAL_THEN `source_monoDecl env source_boolTrueName(EConst source_boolName []) /\
    source_monoDecl env source_boolFalseName(EConst source_boolName [])` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_natOpGuard env c` THEN REWRITE_TAC[SOURCE_NAT_OP_GUARD] THEN
    ASM_REWRITE_TAC[SOURCE_NAT_GROUND_PIN_MONO] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\n. source_monoDecl env n(source_natPinnedType n))(source_natOpDeps c)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_NAT_PINNED_DECL; GSYM ALL_MEM]; ALL_TAC] THEN
  UNDISCH_TAC `MEM c source_natWfNames` THEN REWRITE_TAC[SOURCE_NAT_WF_NAMES; MEM] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE(SOURCE_NAT_OP_DEPS::SOURCE_NAT_PINNED_TYPE::SOURCE_NATIVE_BINARY_COD::ALL::MEM::source_native_name_rewrites)) THEN
  REWRITE_TAC(SOURCE_WF_STATEMENTS::LET_DEF::LET_END_DEF::SOURCE_NAT_AP1::SOURCE_NAT_AP2::SOURCE_NAT_EQ::ALL::
    FST::SND::SOURCE_READ_AT::SOURCE_CLOSEN::SUB_0::source_native_name_rewrites) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC(REWRITE_RULE[SOURCE_NAT_EQ] SOURCE_WF_EQ_PARTS_INTRO) THEN
  REPEAT CONJ_TAC THEN REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; SUB_0; ADD_CLAUSES] THEN source_wf_type_tac);;
let source_nat_wf_operand_typing_theorems = [
 "SOURCE_WF_EQ_PARTS_INTRO",SOURCE_WF_EQ_PARTS_INTRO;
 "SOURCE_WF_STATEMENTS_PARTS_TYPED",SOURCE_WF_STATEMENTS_PARTS_TYPED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF OPERAND TYPING VERIFIED] %s\n%!" name) source_nat_wf_operand_typing_theorems;;
