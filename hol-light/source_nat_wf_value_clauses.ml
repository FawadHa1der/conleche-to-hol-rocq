(* The actual Eq model converts inhabited characteristic statements to
   equality of their interpreted operands, in both directions. *)
open Con_leche;;
open Graded_kernel;;
open Source_syntax;;
open Source_nat_context;;
open Source_nat_wf_checks;;
open Source_nat_wf_equality;;
open Source_nat_wf_operand_typing;;
open Source_nat_wf_holds;;
open Source_nat_wf_install_facts;;
let SOURCE_WF_VALUE_EQUATION = new_definition
 `source_wfValueEquation S cval env phi rho e <=>
   match e with EApp(EApp(EApp f t)a)b ->
    interp S cval env(source_readAt 2 a)phi rho=interp S cval env(source_readAt 2 b)phi rho | _ -> F`;;
let SOURCE_WF_READ_EQ = prove
 (`!d t a b. source_readAt d(source_natEq(EConst t [])a b)=
   source_natEq(EConst t [])(source_readAt d a)(source_readAt d b)`,
  REWRITE_TAC[SOURCE_NAT_EQ; SOURCE_READ_AT; SOURCE_CLOSEN]);;
let SOURCE_WF_EQUATION_INHABITED = prove
 (`!S cval env phi rho Gamma e. SetTheory S /\ GradedEnvModel S env cval /\ Env_find env eqName=SOME eqCI /\
   GSat S cval env Gamma phi rho /\ source_wfEquationTyped S cval env Gamma 2 e ==>
   (source_wfValueEquation S cval env phi rho e <=> ?w. st_mem S w(interp S cval env(source_readAt 2 e)phi rho))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WF_EQUATION_TYPED] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`Gamma:kexpr list`;`phi:kname->num`;
    `rho:num->V`;`t:kname`;`source_readAt 2 a`;`source_readAt 2 b`] SOURCE_WF_EQ_READING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_NAT_EQ]) THEN
  ASM_REWRITE_TAC[SOURCE_WF_READ_EQ; SOURCE_WF_VALUE_EQUATION; SOURCE_NAT_EQ] THEN
  ASM_MESON_TAC[ST_EQ_OF_MEM_EQV; ST_MEM_EQV_REFL]);;
let SOURCE_WF_VALUE_CLAUSE = prove
 (`!S cval env phi c st rho. SetTheory S /\ GradedEnvModel S env cval /\ MEM c source_natWfNames /\ source_divModEnvGuard env c /\
   MEM st(source_divModCertStmts c) /\ source_wfHolds S cval env phi st /\ GSat S cval env source_natEquationContext phi rho /\
   ALL(source_wfValueEquation S cval env phi rho)(FST(st:kexpr list#kexpr)) ==> source_wfValueEquation S cval env phi rho(SND(st:kexpr list#kexpr))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find env eqName=SOME eqCI` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_WF_ENV_GUARD]; ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_wfEquationTyped S cval env source_natEquationContext 2)(FST(st:kexpr list#kexpr)) /\
    source_wfEquationTyped S cval env source_natEquationContext 2(SND(st:kexpr list#kexpr))` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`source_natEquationContext`;`2`;`c:kname`] SOURCE_WF_STATEMENTS_PARTS_TYPED) THEN
    ASM_REWRITE_TAC[SOURCE_WF_CONTEXT_SLOTS; GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `st:kexpr list#kexpr`) THEN
    ASM_REWRITE_TAC[ALL_MEM]; ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\h. ?w. st_mem S w(interp S cval env(source_readAt 2 h)phi rho))(FST(st:kexpr list#kexpr))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[GSYM ALL_MEM; SOURCE_WF_EQUATION_INHABITED]; ALL_TAC] THEN
  SUBGOAL_THEN `?w. st_mem S w(interp S cval env(source_readAt 2(SND(st:kexpr list#kexpr)))phi rho)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_WF_HOLDS]; ASM_MESON_TAC[SOURCE_WF_EQUATION_INHABITED]]);;
let source_nat_wf_value_clauses_theorems = [
 "SOURCE_WF_READ_EQ",SOURCE_WF_READ_EQ;
 "SOURCE_WF_EQUATION_INHABITED",SOURCE_WF_EQUATION_INHABITED;
 "SOURCE_WF_VALUE_CLAUSE",SOURCE_WF_VALUE_CLAUSE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF VALUE CLAUSES VERIFIED] %s\n%!" name) source_nat_wf_value_clauses_theorems;;
