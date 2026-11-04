(* Actual accepted structural declarations expose the pre-insertion calls
   and the exact post-insertion pins needed by their semantic certificate. *)
open Con_leche;;
open Source_native;;
open Source_literal_sound;;
open Source_declaration_checks;;
open Source_value_install;;
open Source_nat_pins;;
open Source_nat_equations;;
open Source_nat_structural;;
let SOURCE_NAT_OP_NOT_NAT = prove
 (`!c. MEM c source_natOpNames ==> ~(c=natName)`,
  REWRITE_TAC[SOURCE_NAT_OP_NAMES; MEM] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC(natName::source_native_name_rewrites));;
let SOURCE_NAT_DEFINITION_OWN_LOOKUP = prove
 (`!env cv value hint. Env_find(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(cv_name cv)=
   SOME(CIDefn cv value hint)`,
  REWRITE_TAC[ENV_FIND; env_consts; find_const; ci_name; toConstantVal]);;
let SOURCE_NAT_DEFINITION_CERTIFICATES = prove
 (`!r env cv value hint out. MEM(cv_name cv)source_natOpNames /\ source_checkDefnStructural r env cv value hint=INR out ==>
   out=MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env) /\
   source_checkConstantVal r env cv=INR T /\ source_checkValue r env cv value=INR T /\
   source_natOpGuard out (cv_name cv) /\ ALL(source_natOpStoredOk out)(source_natOpDeps(cv_name cv)) /\
   ALL(\eq. source_call_defeq r env 2 (source_substConst0(cv_name cv)value(FST eq))
     (source_substConst0(cv_name cv)value(SND eq))=INR T)(source_natOpEquations 0 (cv_name cv))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_DEFN_STRUCTURAL_RUN; SOURCE_CHECK_DEFN_RUN] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`;`env:kenv`;`out:kenv`;`cv_name cv`] SOURCE_STRUCTURAL_RUN) THEN
  ASM_REWRITE_TAC[SOURCE_NAT_DEFINITION_OWN_LOOKUP; injectivity "option"; injectivity "constant_info"] THEN MESON_TAC[]);;
let SOURCE_NAT_DEFINITION_PARAMETERS = prove
 (`!r env cv value hint out. MEM(cv_name cv)source_natOpNames /\ source_checkDefnStructural r env cv value hint=INR out ==>
   cv_lparams cv=[]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_DEFN_STRUCTURAL_RUN; SOURCE_CHECK_DEFN_RUN] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`;`env:kenv`;`out:kenv`;`cv_name cv`] SOURCE_STRUCTURAL_PINS) THEN
  ASM_REWRITE_TAC[SOURCE_NAT_OP_STORED_OK; SOURCE_NAT_DEFINITION_OWN_LOOKUP] THEN MESON_TAC[]);;
let SOURCE_NAT_BEFORE_DECL = prove
 (`!r env cv value hint out. MEM(cv_name cv)source_natOpNames /\ source_checkDefnStructural r env cv value hint=INR out ==>
   source_monoDecl env natName (ESort(LSucc LZero))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`;`env:kenv`;`cv:constant_val`;`value:kexpr`;`hint:reducibility_hint`;`out:kenv`]
    SOURCE_NAT_DEFINITION_CERTIFICATES) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(cv_name cv=natName)` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NAT_OP_NOT_NAT]; ALL_TAC] THEN
  SUBGOAL_THEN `source_monoDecl out natName (ESort(LSucc LZero))` MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_GUARD_LITERAL; SOURCE_NAT_GUARD];
    ASM_REWRITE_TAC[SOURCE_MONO_DECL; ENV_FIND; env_consts; find_const; ci_name; toConstantVal]]);;
let source_nat_install_facts_theorems = [
 "SOURCE_NAT_OP_NOT_NAT",SOURCE_NAT_OP_NOT_NAT;
 "SOURCE_NAT_DEFINITION_OWN_LOOKUP",SOURCE_NAT_DEFINITION_OWN_LOOKUP;
 "SOURCE_NAT_DEFINITION_CERTIFICATES",SOURCE_NAT_DEFINITION_CERTIFICATES;
 "SOURCE_NAT_DEFINITION_PARAMETERS",SOURCE_NAT_DEFINITION_PARAMETERS;
 "SOURCE_NAT_BEFORE_DECL",SOURCE_NAT_BEFORE_DECL];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT INSTALL FACTS VERIFIED] %s\n%!" name) source_nat_install_facts_theorems;;
