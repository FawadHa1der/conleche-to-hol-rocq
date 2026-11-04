(* Actual accepted structural declarations establish their recurrence
   equations in the constructed environment, for every typed Nat context. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Source_syntax;;
open Source_constants;;
open Source_declaration_checks;;
open Source_declaration_semantics;;
open Source_value_install;;
open Source_semantic_services;;
open Source_nat_pins;;
open Source_nat_equations;;
open Source_nat_structural;;
open Source_nat_context;;
open Source_nat_fragment;;
open Source_nat_equation_typing;;
open Source_nat_install_facts;;
open Source_nat_installed_equation;;
let SOURCE_NAT_ACCEPTED_EQUATIONS = prove
 (`!S cval env r cv value hint out phi rho ab. SetTheory S /\ GradedEnvModel S env cval /\
   (!phi. source_callsSound S cval env phi r) /\ MEM(cv_name cv)source_natOpNames /\
   source_checkDefnStructural r env cv value hint=INR out /\
   GSat S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out source_natEquationContext phi rho /\
   MEM ab (source_natOpEquations 0(cv_name cv)) ==>
   interp S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out(source_readAt 2(FST ab))phi rho=
   interp S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out(source_readAt 2(SND ab))phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`;`env:kenv`;`cv:constant_val`;`value:kexpr`;`hint:reducibility_hint`;`out:kenv`]
    SOURCE_NAT_DEFINITION_CERTIFICATES) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedEnvModel S out (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DEFN_INSTALL; SOURCE_DEFN_STRUCTURAL_RUN]; ALL_TAC] THEN
  SUBGOAL_THEN `cv_lparams cv=[]` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NAT_DEFINITION_PARAMETERS]; ALL_TAC] THEN
  SUBGOAL_THEN `source_closedWithParams [] value` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_VALUE_SCOPE]; ALL_TAC] THEN
  SUBGOAL_THEN `source_natFragment(FST ab) /\ source_natFragment(SND ab)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_EQUATIONS_FRAGMENT; GSYM ALL_MEM]; ALL_TAC] THEN
  SUBGOAL_THEN `source_natEquationTyped S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out ab` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`;`extend_cval(cv_name cv)(source_valueReading S cval env value)cval`;`out:kenv`;`cv_name cv`]
     SOURCE_NAT_EQUATIONS_TYPED) THEN ASM_REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_defeqClaim S cval env phi 2 (source_substConst0(cv_name cv)value(FST ab))
    (source_substConst0(cv_name cv)value(SND ab))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SOUND; GSYM ALL_MEM]; ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S cval env value phi rho` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DECLARATION_VALUE_TYPED]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_NAT_INSTALLED_EQUATION THEN
  ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[SOURCE_NAT_BEFORE_DECL; SOURCE_NAT_OP_NOT_NAT]);;
let source_nat_certificate_install_theorems = [
 "SOURCE_NAT_ACCEPTED_EQUATIONS",SOURCE_NAT_ACCEPTED_EQUATIONS];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT CERTIFICATE INSTALL VERIFIED] %s\n%!" name) source_nat_certificate_install_theorems;;
