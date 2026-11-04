(* Actual pinned Eq and variable typing for WF characteristic statements. *)
open Con_leche;;
open Graded_kernel;;
open Source_literal_sound;;
open Source_nat_wf_statements;;
let SOURCE_WF_VARIABLE_TYPED = prove
 (`!S cval env Gamma i. ctx_lookup Gamma i=SOME(EConst natName []) ==>
   GInferSem S cval env Gamma(EBVar i)(EConst natName [])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`Gamma:kexpr list`;`i:num`;`EConst natName []`] GINFER_BVAR_SOUND) THEN
  ASM_REWRITE_TAC[liftN]);;
let SOURCE_WF_EQ_SIGNATURE = prove
 (`!S cval env Gamma. GradedEnvModel S env cval /\ Env_find env eqName=SOME eqCI ==>
   GInferSem S cval env Gamma(EConst eqName[LSucc LZero])
    (EForall(ESort(LSucc LZero))(EForall(EBVar 0)(EForall(EBVar 1)(ESort LZero))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`Gamma:kexpr list`;`eqName`;`[LSucc LZero]`;`eqCI`] GINFER_CONST_SOUND) THEN
  ASM_REWRITE_TAC[eqCI; toConstantVal; cv_lparams; cv_type; eqType; instL; LEVEL_SUBST; LEVEL_SUBST_HEAD; LEVEL_SUBST_GO; LENGTH]);;
let SOURCE_WF_EQ_TYPED = prove
 (`!S cval env Gamma t a b. SetTheory S /\ GradedEnvModel S env cval /\ Env_find env eqName=SOME eqCI /\
   GInferSem S cval env Gamma(EConst t [])(ESort(LSucc LZero)) /\
   GInferSem S cval env Gamma a(EConst t []) /\ GInferSem S cval env Gamma b(EConst t []) ==>
   GInferSem S cval env Gamma(source_natEq(EConst t [])a b)(ESort LZero)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GInferSem S cval env Gamma(EConst eqName[LSucc LZero])
    (EForall(ESort(LSucc LZero))(EForall(EBVar 0)(EForall(EBVar 1)(ESort LZero))))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_WF_EQ_SIGNATURE]; ALL_TAC] THEN
  SUBGOAL_THEN `GInferSem S cval env Gamma(EApp(EConst eqName[LSucc LZero])(EConst t []))
    (EForall(EConst t [])(EForall(EConst t [])(ESort LZero)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`Gamma:kexpr list`;`EConst eqName[LSucc LZero]`;
      `EConst t []`;`ESort(LSucc LZero)`;`EForall(EBVar 0)(EForall(EBVar 1)(ESort LZero))`] SOURCE_GINFER_APPLY) THEN
    ASM_REWRITE_TAC[inst0; inst; liftN] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `GInferSem S cval env Gamma(EApp(EApp(EConst eqName[LSucc LZero])(EConst t []))a)
    (EForall(EConst t [])(ESort LZero))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`Gamma:kexpr list`;
      `EApp(EConst eqName[LSucc LZero])(EConst t [])`;`a:kexpr`;`EConst t []`;`EForall(EConst t [])(ESort LZero)`] SOURCE_GINFER_APPLY) THEN
    ASM_REWRITE_TAC[inst0; inst]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`Gamma:kexpr list`;
    `EApp(EApp(EConst eqName[LSucc LZero])(EConst t []))a`;`b:kexpr`;`EConst t []`;`ESort LZero`] SOURCE_GINFER_APPLY) THEN
  ASM_REWRITE_TAC[inst0; inst; SOURCE_NAT_EQ]);;
let source_nat_wf_eq_typing_theorems = [
 "SOURCE_WF_VARIABLE_TYPED",SOURCE_WF_VARIABLE_TYPED;
 "SOURCE_WF_EQ_SIGNATURE",SOURCE_WF_EQ_SIGNATURE;
 "SOURCE_WF_EQ_TYPED",SOURCE_WF_EQ_TYPED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF EQ TYPING VERIFIED] %s\n%!" name) source_nat_wf_eq_typing_theorems;;
