(* The actual WF definition gate exposes monomorphic self, the retained Nat
   declaration, exact proof pairing, and both concrete context lookup slots. *)
open Con_leche;;
open Source_literal_sound;;
open Source_native;;
open Source_native_sound;;
open Source_nat_pins;;
open Source_nat_structural;;
open Source_nat_install_facts;;
open Source_nat_definition_stage;;
open Source_nat_context;;
open Source_nat_wf_claims;;
open Source_nat_wf_context;;
let SOURCE_WF_NOT_NAT = prove
 (`!c. MEM c source_natWfNames ==> ~(c=natName)`,
  REWRITE_TAC[SOURCE_NAT_WF_NAMES; MEM] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC(natName::source_native_name_rewrites));;
let SOURCE_WF_DEFINITION_PARAMETERS = prove
 (`!r pins env cv value hint out. source_checkDefnNative r pins env cv value hint=INR out /\
   MEM(cv_name cv)source_natWfNames ==> cv_lparams cv=[]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`;`pins:nat_pin_set list`;`env:kenv`;`cv:constant_val`;`value:kexpr`;`hint:reducibility_hint`;`out:kenv`]
    SOURCE_DEFN_NATIVE_WF_PINS) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `out=MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env)` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_DEFN_NATIVE_RUN; SOURCE_DEFN_STRUCTURAL_RUN; SOURCE_CHECK_DEFN_RUN];
    REWRITE_TAC[SOURCE_NAT_OP_STORED_OK; SOURCE_NAT_DEFINITION_OWN_LOOKUP; toConstantVal] THEN MESON_TAC[]]);;
let SOURCE_WF_BEFORE_NAT = prove
 (`!r pins env cv value hint out. source_checkDefnNative r pins env cv value hint=INR out /\
   MEM(cv_name cv)source_natWfNames ==> source_monoDecl env natName(ESort(LSucc LZero)) /\
   source_monoDecl out natName(ESort(LSucc LZero))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_monoDecl out natName(ESort(LSucc LZero))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DEFN_NATIVE_WF_PINS; SOURCE_NAT_GUARD; SOURCE_NAT_GUARD_LITERAL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `~(cv_name cv=natName)` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_WF_NOT_NAT]; ALL_TAC] THEN
  SUBGOAL_THEN `out=MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DEFN_NATIVE_RUN; SOURCE_DEFN_STRUCTURAL_RUN; SOURCE_CHECK_DEFN_RUN]; ALL_TAC] THEN
  UNDISCH_TAC `source_monoDecl out natName(ESort(LSucc LZero))` THEN
  ASM_REWRITE_TAC[SOURCE_MONO_DECL; ENV_FIND; env_consts; find_const; ci_name; toConstantVal]);;
let SOURCE_WF_CLAIMS_MEMBER = prove
 (`!sts S cval env phi c value proofs st. source_wfClaims S cval env phi c value sts proofs /\ MEM st sts ==>
   ?proof. source_wfClaim S cval env phi c value st proof`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `proofs:kexpr list` (cases "list")) THEN
  REWRITE_TAC[SOURCE_WF_CLAIMS; MEM] THEN ASM_MESON_TAC[]);;
let SOURCE_WF_CONTEXT_SLOTS = prove
 (`ctx_lookup source_natEquationContext(2-1)=SOME(EConst natName []) /\
   ctx_lookup source_natEquationContext(2-1-1)=SOME(EConst natName []) /\
   !h1 h2. ctx_lookup(source_wfContext h1 h2)(4-1)=SOME(EConst natName []) /\
    ctx_lookup(source_wfContext h1 h2)(4-1-1)=SOME(EConst natName [])`,
  REWRITE_TAC[SOURCE_NAT_EQUATION_CONTEXT; SOURCE_WF_CONTEXT] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ctx_lookup; liftN] THEN CONV_TAC NUM_REDUCE_CONV);;
let source_nat_wf_install_facts_theorems = [
 "SOURCE_WF_NOT_NAT",SOURCE_WF_NOT_NAT;
 "SOURCE_WF_DEFINITION_PARAMETERS",SOURCE_WF_DEFINITION_PARAMETERS;
 "SOURCE_WF_BEFORE_NAT",SOURCE_WF_BEFORE_NAT;
 "SOURCE_WF_CLAIMS_MEMBER",SOURCE_WF_CLAIMS_MEMBER;
 "SOURCE_WF_CONTEXT_SLOTS",SOURCE_WF_CONTEXT_SLOTS];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF INSTALL FACTS VERIFIED] %s\n%!" name) source_nat_wf_install_facts_theorems;;
