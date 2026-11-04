(* All actual WF hypotheses and conclusions have type Prop, derived from
   accepted stored pins and the two concrete Nat-variable lookup slots. *)
open Con_leche;;
open Source_literal_sound;;
open Source_native;;
open Source_native_sound;;
open Source_nat_pins;;
open Source_nat_signatures;;
open Source_nat_equation_typing;;
open Source_nat_term_typing;;
open Source_nat_wf_statements;;
open Source_nat_wf_checks;;
open Source_nat_wf_eq_typing;;
let SOURCE_WF_BLE_DEPENDENCY = prove
 (`!c. MEM c source_natWfNames ==> MEM source_natBleName(source_natOpDeps c)`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_WF_NAMES; MEM] THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC(SOURCE_NAT_OP_DEPS::MEM::source_native_name_rewrites));;
let SOURCE_WF_BOOL_TYPE = prove
 (`!env. source_natOpStoredOk env source_natBleName ==> source_monoDecl env source_boolName(ESort(LSucc LZero))`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_STORED_OK_EXACT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `cv_type cv=source_natPinnedType source_natBleName` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_TYPE_PIN_EXACT]; ALL_TAC] THEN
  UNDISCH_TAC `source_natOpTyPinned env source_natBleName(cv_type cv)` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC(SOURCE_NAT_PINNED_TYPE::SOURCE_NATIVE_BINARY_COD::SOURCE_NAT_OP_TYPE_PIN::SOURCE_NAT_OP_COD::
    SOURCE_NAT_GROUND_PIN_MONO::source_native_name_rewrites) THEN MESON_TAC[]);;
let rec source_wf_type_tac goal =
 FIRST [MATCH_MP_TAC(REWRITE_RULE[SOURCE_NAT_EQ] SOURCE_WF_EQ_TYPED) THEN REPEAT CONJ_TAC THEN source_wf_type_tac;
        MATCH_MP_TAC SOURCE_WF_VARIABLE_TYPED THEN ASM_REWRITE_TAC[SUB_0; ADD_CLAUSES];
        MATCH_MP_TAC SOURCE_NAT_TERM_CONSTANT THEN ASM_MESON_TAC[];
        MATCH_MP_TAC SOURCE_NAT_TERM_UNARY THEN REPEAT CONJ_TAC THEN source_wf_type_tac;
        MATCH_MP_TAC SOURCE_NAT_TERM_BINARY THEN REPEAT CONJ_TAC THEN source_wf_type_tac;
        MATCH_MP_TAC SOURCE_GINFER_MONO THEN ASM_REWRITE_TAC[instL; MAP; LEVEL_SUBST] THEN ASM_MESON_TAC[];
        ASM_MESON_TAC[]] goal;;
let SOURCE_WF_STATEMENTS_TYPED = prove
 (`!S cval env Gamma d c. SetTheory S /\ GradedEnvModel S env cval /\ MEM c source_natWfNames /\ source_divModEnvGuard env c /\
   ctx_lookup Gamma(d-1)=SOME(EConst natName []) /\ ctx_lookup Gamma(d-1-1)=SOME(EConst natName []) ==>
   ALL(\st. ALL(\h. GInferSem S cval env Gamma(source_readAt d h)(ESort LZero))(FST st) /\
     GInferSem S cval env Gamma(source_readAt d(SND st))(ESort LZero))(source_divModCertStmts c)`,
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
  REPEAT CONJ_TAC THEN source_wf_type_tac);;
let source_nat_wf_statement_typing_theorems = [
 "SOURCE_WF_BLE_DEPENDENCY",SOURCE_WF_BLE_DEPENDENCY;
 "SOURCE_WF_BOOL_TYPE",SOURCE_WF_BOOL_TYPE;
 "SOURCE_WF_STATEMENTS_TYPED",SOURCE_WF_STATEMENTS_TYPED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF STATEMENT TYPING VERIFIED] %s\n%!" name) source_nat_wf_statement_typing_theorems;;
