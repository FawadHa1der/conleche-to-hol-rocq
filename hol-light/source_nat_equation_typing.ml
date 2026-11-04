(* Every actual structural certificate has both sides in the same type,
   derived from the stored operation/dependency and Bool constructor pins. *)
open Con_leche;;
open Graded_kernel;;
open Source_syntax;;
open Source_literal_sound;;
open Source_native;;
open Source_native_sound;;
open Source_nat_pins;;
open Source_nat_equations;;
open Source_nat_context;;
open Source_nat_signatures;;
open Source_nat_term_typing;;
let SOURCE_NAT_EQUATION_TYPED = new_definition
 `source_natEquationTyped S cval env ab <=> ?t.
   GInferSem S cval env source_natEquationContext (source_readAt 2(FST ab))(EConst t []) /\
   GInferSem S cval env source_natEquationContext (source_readAt 2(SND ab))(EConst t [])`;;
let SOURCE_NAT_GROUND_PIN_MONO = prove
 (`!env n ty. source_natGroundPin env n ty <=> source_monoDecl env n ty`,
  REWRITE_TAC[SOURCE_NAT_GROUND_PIN_EXACT; SOURCE_MONO_DECL]);;
let rec source_nat_term_tac goal =
 FIRST [MATCH_ACCEPT_TAC SOURCE_NAT_TERM_VARIABLE0;
        MATCH_ACCEPT_TAC SOURCE_NAT_TERM_VARIABLE1;
        MATCH_MP_TAC SOURCE_NAT_TERM_CONSTANT THEN ASM_MESON_TAC[];
        MATCH_MP_TAC SOURCE_NAT_TERM_UNARY THEN REPEAT CONJ_TAC THEN source_nat_term_tac;
        MATCH_MP_TAC SOURCE_NAT_TERM_BINARY THEN REPEAT CONJ_TAC THEN source_nat_term_tac;
        ASM_MESON_TAC[]] goal;;
let source_nat_equation_tac ty =
 REPEAT CONJ_TAC THEN EXISTS_TAC ty THEN CONJ_TAC THEN source_nat_term_tac;;
let SOURCE_NAT_EQUATIONS_TYPED = prove
 (`!S cval env c. SetTheory S /\ GradedEnvModel S env cval /\ MEM c source_natOpNames /\
   source_natOpGuard env c /\ ALL(source_natOpStoredOk env)(source_natOpDeps c) ==>
   ALL(source_natEquationTyped S cval env)(source_natOpEquations 0 c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_monoDecl env natZeroName (EConst natName []) /\
    source_monoDecl env natSuccName (EForall(EConst natName [])(EConst natName []))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_GUARD; SOURCE_NAT_GUARD_LITERAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\n. source_monoDecl env n (source_natPinnedType n))(source_natOpDeps c)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_NAT_PINNED_DECL; GSYM ALL_MEM]; ALL_TAC] THEN
  UNDISCH_TAC `MEM c source_natOpNames` THEN REWRITE_TAC[SOURCE_NAT_OP_NAMES; MEM] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE(SOURCE_NAT_OP_DEPS::SOURCE_NAT_OP_GUARD::SOURCE_NAT_PINNED_TYPE::SOURCE_NATIVE_BINARY_COD::
    SOURCE_NAT_GROUND_PIN_MONO::ALL::MEM::source_native_name_rewrites)) THEN
  REWRITE_TAC(SOURCE_NAT_EQUATIONS::LET_DEF::LET_END_DEF::ALL::SOURCE_NAT_EQUATION_TYPED::FST::SND::
    SOURCE_NAT_AP1::SOURCE_NAT_AP2::SOURCE_READ_AT::SOURCE_CLOSEN::source_native_name_rewrites) THEN
  CONV_TAC NUM_REDUCE_CONV THENL
   [source_nat_equation_tac `natName`; source_nat_equation_tac `natName`; source_nat_equation_tac `natName`;
    source_nat_equation_tac `natName`; source_nat_equation_tac `natName`;
    source_nat_equation_tac `source_boolName`; source_nat_equation_tac `source_boolName`]);;
let source_nat_equation_typing_theorems = [
 "SOURCE_NAT_GROUND_PIN_MONO",SOURCE_NAT_GROUND_PIN_MONO;
 "SOURCE_NAT_EQUATIONS_TYPED",SOURCE_NAT_EQUATIONS_TYPED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT EQUATION TYPING VERIFIED] %s\n%!" name) source_nat_equation_typing_theorems;;
