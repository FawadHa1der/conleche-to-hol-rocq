(* Accepted structural certificates determine the exact native outputs,
   preserving the source power cutoff and its Bool constant results. *)
open Con_leche;;
open Spine_model;;
open Source_literal_sound;;
open Source_native;;
open Source_nat_pins;;
open Source_nat_invariant;;
open Source_nat_recurrence;;
open Source_nat_ground_context;;
open Source_nat_equation_laws;;
let SOURCE_NAT_DEPENDENCIES_STORED = prove
 (`!env c. source_natOpGuard env c ==> ALL(source_natOpStored env)(source_natOpDeps c)`,
  REWRITE_TAC[SOURCE_NAT_OP_GUARD; GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `source_natMonoDef env x` MP_TAC THENL [ASM_MESON_TAC[];
    REWRITE_TAC[SOURCE_NAT_MONO_DEF_EXACT] THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_NAT_OP_STORED]]);;
let SOURCE_NAT_BOOLEAN_GRADE = prove
 (`!S cval env phi rho c b. (c=source_natBeqName \/ c=source_natBleName) /\ source_natOpGuard env c ==>
   GradedDenoted S cval env (EConst(if b then source_boolTrueName else source_boolFalseName)[])phi rho`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `source_natGroundPin env source_boolTrueName(EConst source_boolName []) /\
    source_natGroundPin env source_boolFalseName(EConst source_boolName [])` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_natOpGuard env c` THEN REWRITE_TAC[SOURCE_NAT_OP_GUARD] THEN COND_CASES_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[GradedDenoted] THEN ASM_MESON_TAC[SOURCE_NAT_GROUND_PIN_EXACT; LENGTH]);;
let source_nat_ground_arith th =
 MP_TAC(ISPECL [`st_app S`;`source_natValue S cval env phi`;`source_natNumber S cval phi`;`source_natOpStored env`] th) THEN
 ASM_REWRITE_TAC[] THEN DISCH_TAC;;
let SOURCE_NAT_RECURRENCE_RESULT = prove
 (`!S cval env phi rho c a b out.
   source_natRecurrenceLaws(st_app S)(source_natValue S cval env phi)(source_natNumber S cval phi)(source_natOpStored env) /\
   MEM c source_natOpNames /\ MEM c source_natBinaryNames /\ source_natOpStored env c /\ source_natOpGuard env c /\
   source_natOpResult c a b=SOME out ==>
   GradedDenoted S cval env out phi rho /\
   interp S cval env(EApp(EApp(EConst c [])(ELit(LitNat a)))(ELit(LitNat b)))phi rho=interp S cval env out phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_natLitSupported env /\ ALL(source_natOpStored env)(source_natOpDeps c)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_GUARD_LITERAL; SOURCE_NAT_DEPENDENCIES_STORED]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. source_natOp1(st_app S)(source_natValue S cval env phi)natSuccName(source_natNumber S cval phi n)=source_natNumber S cval phi(SUC n)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_VALUE_SUCC]; ALL_TAC] THEN
  MAP_EVERY source_nat_ground_arith [SOURCE_NAT_RECURRENCE_ADD;SOURCE_NAT_RECURRENCE_SUB;SOURCE_NAT_RECURRENCE_MUL;
    SOURCE_NAT_RECURRENCE_POW;SOURCE_NAT_RECURRENCE_BEQ;SOURCE_NAT_RECURRENCE_BLE] THEN
  SUBGOAL_THEN `!n. GradedDenoted S cval env(ELit(LitNat n))phi rho` ASSUME_TAC THENL
   [REWRITE_TAC[GradedDenoted; WellDenoted_lit] THEN ASM_MESON_TAC[SOURCE_NAT_SUPPORTED_WF]; ALL_TAC] THEN
  SUBGOAL_THEN `c=source_natBeqName \/ c=source_natBleName ==>
    !flag. GradedDenoted S cval env(EConst(if flag then source_boolTrueName else source_boolFalseName)[])phi rho` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_BOOLEAN_GRADE]; ALL_TAC] THEN
  UNDISCH_TAC `MEM c source_natOpNames` THEN REWRITE_TAC[SOURCE_NAT_OP_NAMES; MEM] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE(SOURCE_NAT_BINARY_NAMES::SOURCE_NAT_OP_DEPS::SOURCE_NAT_OP_RESULT::ALL::MEM::
    SOURCE_NAT_OP1::SOURCE_NAT_OP2::source_native_name_rewrites)) THEN
  REWRITE_TAC(el 4(CONJUNCTS interp)::SOURCE_NAT_CONSTANT_READING::SOURCE_NAT_LITERAL_READING::source_native_name_rewrites) THEN
  ASM_REWRITE_TAC[] THEN
  TRY(FIRST_ASSUM(fun th -> if concl th=`F` then CONTR_TAC th else failwith "not false")) THEN
  TRY(FIRST_X_ASSUM(fun th -> if is_cond(fst(dest_eq(concl th))) then
    MP_TAC th THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"] THEN DISCH_TAC
    else failwith "not conditional output")) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[injectivity "option"]) THEN
  FIRST_X_ASSUM(fun th -> if snd(dest_eq(concl th))=`out:kexpr` then SUBST_ALL_TAC(SYM th)
    else failwith "not output equality") THEN
  REWRITE_TAC[SOURCE_NAT_LITERAL_READING; SOURCE_NAT_CONSTANT_READING] THEN
  ASM_SIMP_TAC[] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_MESON_TAC[]);;
let SOURCE_NAT_CERTIFIED_RESULT = prove
 (`!S cval env phi rho c a b out. SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\
   MEM c source_natOpNames /\ MEM c source_natBinaryNames /\ source_natOpStored env c /\ source_natOpResult c a b=SOME out ==>
   GradedDenoted S cval env out phi rho /\
   interp S cval env(EApp(EApp(EConst c [])(ELit(LitNat a)))(ELit(LitNat b)))phi rho=interp S cval env out phi rho`,
  MESON_TAC[SOURCE_NAT_CERTIFIED_LAWS; SOURCE_NAT_CERTIFIED; SOURCE_NAT_RECURRENCE_RESULT]);;
let source_nat_ground_result_theorems = [
 "SOURCE_NAT_DEPENDENCIES_STORED",SOURCE_NAT_DEPENDENCIES_STORED;
 "SOURCE_NAT_BOOLEAN_GRADE",SOURCE_NAT_BOOLEAN_GRADE;
 "SOURCE_NAT_RECURRENCE_RESULT",SOURCE_NAT_RECURRENCE_RESULT;
 "SOURCE_NAT_CERTIFIED_RESULT",SOURCE_NAT_CERTIFIED_RESULT];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT GROUND RESULT VERIFIED] %s\n%!" name) source_nat_ground_result_theorems;;
