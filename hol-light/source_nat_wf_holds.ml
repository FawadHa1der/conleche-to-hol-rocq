(* Every selected actual characteristic statement is realized by its checked
   proof. Its shapes, signatures, Nat slots and application cases are derived. *)
open Con_leche;;
open Graded_kernel;;
open Source_value_install;;
open Source_nat_context;;
open Source_nat_wf_context;;
open Source_nat_wf_fragment;;
open Source_nat_wf_statement_typing;;
open Source_nat_wf_install_facts;;
open Source_nat_wf_clauses;;
let SOURCE_WF_HOLDS = new_definition
 `source_wfHolds S cval env phi st <=> !rho. GSat S cval env source_natEquationContext phi rho /\
   ALL(\h. ?w. st_mem S w(interp S cval env(source_readAt 2 h)phi rho))(FST st) ==>
   ?w. st_mem S w(interp S cval env(source_readAt 2(SND st))phi rho)`;;
let SOURCE_WF_LENGTH_CASES = prove
 (`!xs:kexpr list. LENGTH xs=1 \/ LENGTH xs=2 ==> (?h. xs=[h]) \/ (?h1 h2. xs=[h1;h2])`,
  GEN_TAC THEN MP_TAC(ISPEC `xs:kexpr list` (cases "list")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `h:kexpr` (X_CHOOSE_THEN `tl:kexpr list` SUBST1_TAC))) THENL
   [REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MP_TAC(ISPEC `tl:kexpr list` (cases "list")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `h2:kexpr` (X_CHOOSE_THEN `rest:kexpr list` SUBST1_TAC))) THENL
   [MESON_TAC[];
    REWRITE_TAC[LENGTH; num_CONV `1`; num_CONV `2`; SUC_INJ; NOT_SUC; LENGTH_EQ_NIL] THEN MESON_TAC[]]);;
let SOURCE_WF_CERTIFICATE_HOLDS = prove
 (`!S cval env cv value hint phi hyps target proof. SetTheory S /\ GradedEnvModel S env cval /\
   GradedEnvModel S (MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))
    (extend_cval(cv_name cv)(source_valueReading S cval env value)cval) /\
   source_monoDecl env natName(ESort(LSucc LZero)) /\ cv_lparams cv=[] /\ source_closedWithParams [] value /\
   (!sigma. GradedDenoted S cval env value phi sigma) /\ MEM(cv_name cv)source_natWfNames /\
   source_divModEnvGuard(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(cv_name cv) /\
   MEM(hyps,target)(source_divModCertStmts(cv_name cv)) /\ source_wfClaim S cval env phi(cv_name cv)value(hyps,target)proof ==>
   source_wfHolds S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)
    (MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))phi(hyps,target)`,
  let ne=`MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env)` in
  let nv=`extend_cval(cv_name cv)(source_valueReading S cval env value)cval` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(cv_name cv=natName)` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_WF_NOT_NAT]; ALL_TAC] THEN
  MP_TAC(SPECL [`cv_name cv`;`(hyps,target):kexpr list#kexpr`] SOURCE_WF_STATEMENT_SHAPES) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC(CONJUNCTS th)) THEN
  SUBGOAL_THEN `ALL(\h. GInferSem S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)
    (MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))source_natEquationContext(source_readAt 2 h)(ESort LZero))hyps` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`;nv;ne;`source_natEquationContext`;`2`;`cv_name cv`] SOURCE_WF_STATEMENTS_TYPED) THEN
    ASM_REWRITE_TAC[SOURCE_WF_CONTEXT_SLOTS; GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `(hyps,target):kexpr list#kexpr`) THEN
    ASM_REWRITE_TAC[FST; SND; ALL_MEM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!h1 h2. GInferSem S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)
    (MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_wfContext h1 h2)(source_readAt 4 target)(ESort LZero)` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MP_TAC(ISPECL [`S:st_ops`;nv;ne;`source_wfContext h1 h2`;`4`;`cv_name cv`] SOURCE_WF_STATEMENTS_TYPED) THEN
    ASM_REWRITE_TAC[SOURCE_WF_CONTEXT_SLOTS; GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `(hyps,target):kexpr list#kexpr`) THEN
    ASM_REWRITE_TAC[FST; SND] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `hyps:kexpr list` SOURCE_WF_LENGTH_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `h1:kexpr` SUBST_ALL_TAC)
    (X_CHOOSE_THEN `h1:kexpr` (X_CHOOSE_THEN `h2:kexpr` SUBST_ALL_TAC))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN REWRITE_TAC[SOURCE_WF_HOLDS; FST; SND; ALL] THEN
  X_GEN_TAC `rho:num->V` THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`cv:constant_val`;`value:kexpr`;`hint:reducibility_hint`;
     `phi:kname->num`;`h1:kexpr`;`target:kexpr`;`proof:kexpr`;`rho:num->V`;`w:V`] SOURCE_WF_CLAUSE_ONE) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`cv:constant_val`;`value:kexpr`;`hint:reducibility_hint`;
     `phi:kname->num`;`h1:kexpr`;`h2:kexpr`;`target:kexpr`;`proof:kexpr`;`rho:num->V`;`w:V`;`w':V`] SOURCE_WF_CLAUSE_TWO) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let source_nat_wf_holds_theorems = ["SOURCE_WF_LENGTH_CASES",SOURCE_WF_LENGTH_CASES;"SOURCE_WF_CERTIFICATE_HOLDS",SOURCE_WF_CERTIFICATE_HOLDS];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF HOLDS VERIFIED] %s\n%!" name) source_nat_wf_holds_theorems;;
