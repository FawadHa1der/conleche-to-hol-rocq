(* Accepted recurrence equations persist across graded environment growth. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Recursor_transfer;;
open Source_syntax;;
open Source_claims;;
open Source_literal_sound;;
open Source_native;;
open Source_nat_pins;;
open Source_nat_equations;;
open Source_nat_context;;
open Source_nat_equation_typing;;
open Source_nat_growth;;
let SOURCE_NAT_HOLDS = new_definition
 `source_natHolds S cval env phi c <=> !rho ab.
   GSat S cval env source_natEquationContext phi rho /\ MEM ab(source_natOpEquations 0 c) ==>
   interp S cval env (source_readAt 2(FST ab))phi rho=interp S cval env (source_readAt 2(SND ab))phi rho`;;
let SOURCE_NAT_CERTIFIED = new_definition
 `source_natCertified S cval env <=> !phi c. MEM c source_natOpNames /\ source_natOpStored env c ==>
   source_natOpGuard env c /\ ALL(source_natOpStoredOk env)(source_natOpDeps c) /\ source_natHolds S cval env phi c`;;
let SOURCE_NAT_CERTIFIED_EMPTY = prove
 (`!S cval. source_natCertified S cval Env_empty`,
  REWRITE_TAC[SOURCE_NAT_CERTIFIED; SOURCE_NAT_OP_STORED; ENV_EMPTY; ENV_FIND; env_consts; find_const]);;
let SOURCE_NAT_CONTEXT_GROWTH_BACK = prove
 (`!S cval env cval' env' phi rho. SetTheory S /\ GradedEnvModel S env cval /\
   source_monoDecl env natName (ESort(LSucc LZero)) /\ GradedTransfer S cval env cval' env' /\
   GSat S cval' env' source_natEquationContext phi rho ==>
   GSat S cval env source_natEquationContext phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!rr. interp S cval' env' (EConst natName [])phi rr=interp S cval env (EConst natName [])phi rr` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_CONTEXT_GRADE; SOURCE_GRADEDTY; GradedTransfer]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`] SOURCE_NAT_CONTEXT_SAT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `GSat S cval' env' source_natEquationContext phi rho` THEN
  REWRITE_TAC[SOURCE_NAT_EQUATION_CONTEXT; GSat] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[interp; shiftE; LT; ADD_CLAUSES] THEN MESON_TAC[]);;
let SOURCE_NAT_HOLDS_GROWTH = prove
 (`!S cval env cval' env' phi c. SetTheory S /\ GradedEnvModel S env cval /\
   GradedTransfer S cval env cval' env' /\ MEM c source_natOpNames /\ source_natOpGuard env c /\
   ALL(source_natOpStoredOk env)(source_natOpDeps c) /\ source_natHolds S cval env phi c ==>
   source_natHolds S cval' env' phi c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_NAT_HOLDS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GSat S cval env source_natEquationContext phi rho` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NAT_CONTEXT_GROWTH_BACK THEN MAP_EVERY EXISTS_TAC [`cval':kname->(kname->num)->V`;`env':kenv`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NAT_GUARD; SOURCE_NAT_GUARD_LITERAL]; ALL_TAC] THEN
  SUBGOAL_THEN `?t. GInferSem S cval env source_natEquationContext (source_readAt 2(FST ab))(EConst t []) /\
    GInferSem S cval env source_natEquationContext (source_readAt 2(SND ab))(EConst t [])` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_EQUATIONS_TYPED; GSYM ALL_MEM; SOURCE_NAT_EQUATION_TYPED]; ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S cval env (source_readAt 2(FST ab))phi rho /\
    GradedDenoted S cval env (source_readAt 2(SND ab))phi rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GINFER_AT]; ALL_TAC] THEN
  ASM_MESON_TAC[GradedTransfer; SOURCE_NAT_HOLDS]);;
let SOURCE_NAT_CERTIFIED_CONSERVATIVE = prove
 (`!S cval env cval' env'. SetTheory S /\ GradedEnvModel S env cval /\ GradedTransfer S cval env cval' env' /\
   source_lookupGrowth env env' /\ (!c. MEM c source_natOpNames /\ source_natOpStored env' c ==> source_natOpStored env c) /\
   source_natCertified S cval env ==> source_natCertified S cval' env'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_CERTIFIED] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_natOpGuard env c /\ ALL(source_natOpStoredOk env)(source_natOpDeps c) /\ source_natHolds S cval env phi c`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_NAT_GUARD_GROWTH; SOURCE_NAT_DEPENDENCIES_GROWTH; SOURCE_NAT_HOLDS_GROWTH]);;
let source_nat_invariant_theorems = [
 "SOURCE_NAT_CERTIFIED_EMPTY",SOURCE_NAT_CERTIFIED_EMPTY;
 "SOURCE_NAT_CONTEXT_GROWTH_BACK",SOURCE_NAT_CONTEXT_GROWTH_BACK;
 "SOURCE_NAT_HOLDS_GROWTH",SOURCE_NAT_HOLDS_GROWTH;
 "SOURCE_NAT_CERTIFIED_CONSERVATIVE",SOURCE_NAT_CERTIFIED_CONSERVATIVE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT INVARIANT VERIFIED] %s\n%!" name) source_nat_invariant_theorems;;
