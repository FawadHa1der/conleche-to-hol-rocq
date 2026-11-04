(* The actual successful source WF definition branch establishes all installed
   characteristic clauses. No recurrence law or semantic proof is assumed. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Source_declaration_checks;;
open Source_declaration_semantics;;
open Source_value_install;;
open Source_nat_structural;;
open Source_nat_definition_stage;;
open Source_nat_wf_claims;;
open Source_nat_wf_install_facts;;
open Source_nat_wf_holds;;
let SOURCE_WF_ACCEPTED_CLAUSES = prove
 (`!S cval env r pins cv value hint out phi. SetTheory S /\ GradedEnvModel S env cval /\
   (!phi. source_callsSound S cval env phi r) /\ MEM(cv_name cv)source_natWfNames /\
   source_checkDefnNative r pins env cv value hint=INR out ==>
   ALL(source_wfHolds S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out phi)
     (source_divModCertStmts(cv_name cv))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkConstantVal r env cv=INR T /\ source_checkValue r env cv value=INR T /\
    out=MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DEFN_NATIVE_RUN; SOURCE_DEFN_STRUCTURAL_RUN; SOURCE_CHECK_DEFN_RUN]; ALL_TAC] THEN
  SUBGOAL_THEN `GradedEnvModel S out(extend_cval(cv_name cv)(source_valueReading S cval env value)cval)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`cv:constant_val`;
     `value:kexpr`;`CIDefn cv value hint`] SOURCE_VALUE_INSTALL) THEN
    ASM_REWRITE_TAC[toConstantVal; ci_name; const_value; injectivity "option"] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `cv_lparams cv=[]` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_WF_DEFINITION_PARAMETERS]; ALL_TAC] THEN
  SUBGOAL_THEN `source_closedWithParams [] value` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CHECK_VALUE_SCOPE]; ALL_TAC] THEN
  SUBGOAL_THEN `!sigma. GradedDenoted S cval env value phi sigma` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DECLARATION_VALUE_TYPED]; ALL_TAC] THEN
  SUBGOAL_THEN `source_monoDecl env natName(ESort(LSucc LZero)) /\ source_divModEnvGuard out(cv_name cv)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_WF_BEFORE_NAT; SOURCE_DEFN_NATIVE_WF_PINS]; ALL_TAC] THEN
  SUBGOAL_THEN `?ps. source_wfClaims S cval env phi(cv_name cv)value(source_divModCertStmts(cv_name cv))
    (source_divModCertProofs ps(cv_name cv))` (X_CHOOSE_THEN `ps:nat_pin_set` ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_DEFN_NATIVE_WF_CERTIFICATES; SOURCE_WF_ACCEPTED_CLAIMS]; ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `st:kexpr list#kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?proof. source_wfClaim S cval env phi(cv_name cv)value st proof`
    (X_CHOOSE_THEN `proof:kexpr` ASSUME_TAC) THENL [ASM_MESON_TAC[SOURCE_WF_CLAIMS_MEMBER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`cv:constant_val`;`value:kexpr`;`hint:reducibility_hint`;
    `phi:kname->num`;`FST(st:kexpr list#kexpr)`;`SND(st:kexpr list#kexpr)`;`proof:kexpr`] SOURCE_WF_CERTIFICATE_HOLDS) THEN
  ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[]);;
let source_nat_wf_accepted_theorems = ["SOURCE_WF_ACCEPTED_CLAUSES",SOURCE_WF_ACCEPTED_CLAUSES];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF ACCEPTED VERIFIED] %s\n%!" name) source_nat_wf_accepted_theorems;;
