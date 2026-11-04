(* Exact compiler-trust signatures and stored declaration guards. *)
open Con_leche;;
open Source_native;;
open Source_axiom_pins;;
let SOURCE_TRUE_NAME = new_definition `source_trueName=NStr NAnon [84;114;117;101]`;;
let SOURCE_TRUE_INTRO_NAME = new_definition `source_trueIntroName=NStr source_trueName [105;110;116;114;111]`;;
let SOURCE_LEAN_NAME = new_definition `source_leanName=NStr NAnon [76;101;97;110]`;;
let SOURCE_TRUST_COMPILER_NAME = new_definition `source_trustCompilerName=NStr source_leanName [116;114;117;115;116;67;111;109;112;105;108;101;114]`;;
let SOURCE_REDUCE_NAT_NAME = new_definition `source_reduceNatName=NStr source_leanName [114;101;100;117;99;101;78;97;116]`;;
let SOURCE_REDUCE_BOOL_NAME = new_definition `source_reduceBoolName=NStr source_leanName [114;101;100;117;99;101;66;111;111;108]`;;
let SOURCE_OF_REDUCE_NAT_NAME = new_definition `source_ofReduceNatName=NStr source_leanName [111;102;82;101;100;117;99;101;78;97;116]`;;
let SOURCE_OF_REDUCE_BOOL_NAME = new_definition `source_ofReduceBoolName=NStr source_leanName [111;102;82;101;100;117;99;101;66;111;111;108]`;;
let SOURCE_REDUCE_OP_NAMES = new_definition `source_reduceOpNames=[source_reduceNatName;source_reduceBoolName]`;;
let SOURCE_OF_REDUCE_OP = new_definition `source_ofReduceOp n=if n=source_ofReduceNatName then source_reduceNatName else source_reduceBoolName`;;
let SOURCE_TRUE_CV_A = new_definition `source_trueCvA=MK_constant_val source_trueName [] (ESort LZero)`;;
let SOURCE_TRUE_INTRO_CV_A = new_definition `source_trueIntroCvA=MK_constant_val source_trueIntroName [] (EConst source_trueName [])`;;
let SOURCE_TRUST_COMPILER_A = new_definition `source_trustCompilerA=MK_constant_val source_trustCompilerName [] (EConst source_trueName [])`;;
let SOURCE_BOOL_CV_A = new_definition `source_boolCvA=MK_constant_val source_boolName [] (ESort(LSucc LZero))`;;
let SOURCE_REDUCE_ELEM_TY = new_definition `source_reduceElemTy c=if c=source_reduceNatName then EConst natName [] else EConst source_boolName []`;;
let SOURCE_REDUCE_OP_RAW = new_definition `source_reduceOpRaw c=MK_constant_val c [] (EForall (source_reduceElemTy c)(source_reduceElemTy c))`;;
let SOURCE_OF_REDUCE_RAW = new_definition
 `source_ofReduceRaw n=let c=source_ofReduceOp n in let ty=source_reduceElemTy c in
   MK_constant_val n [] (EForall ty(EForall ty
    (EForall (q_ap3 (EConst eqName [LSucc LZero])ty(EApp (EConst c [])(EBVar 1))(EBVar 0))
      (q_ap3 (EConst eqName [LSucc LZero])ty(EBVar 2)(EBVar 1)))))`;;
let SOURCE_REDUCE_OP_CV_A = new_definition
 `source_reduceOpCvA c=if c=source_reduceNatName then source_reduceOpRaw source_reduceNatName else source_reduceOpRaw source_reduceBoolName`;;
let SOURCE_OF_REDUCE_PIN_A = new_definition
 `source_ofReducePinA n=if n=source_ofReduceNatName then source_ofReduceRaw source_ofReduceNatName else source_ofReduceRaw source_ofReduceBoolName`;;
let SOURCE_TRUST_COMPILER_OK = new_definition
 `source_trustCompilerOk env cv <=> source_indPin (Env_find env source_trueName) source_trueCvA /\
   source_ctorPin (Env_find env source_trueIntroName) 0 0 source_trueIntroCvA /\ source_matchesPin cv source_trustCompilerA`;;
let SOURCE_REDUCE_STORED_OK = new_definition
 `source_reduceStoredOk env c <=> match Env_find env c with
   SOME(CIAxiom cv) -> source_matchesPin cv (source_reduceOpCvA c) | _ -> F`;;
let SOURCE_REDUCE_ELEM_OK = new_definition
 `source_reduceElemOk env c <=> if c=source_reduceNatName then Env_find env natName=SOME n_natRaw
   else source_indPin (Env_find env source_boolName) source_boolCvA`;;
let SOURCE_OF_REDUCE_AX_OK = new_definition
 `source_ofReduceAxOk env cv <=> let c=source_ofReduceOp(cv_name cv) in
   source_eqPresent env /\ source_reduceElemOk env c /\ source_reduceStoredOk env c /\ source_matchesPin cv(source_ofReducePinA(cv_name cv))`;;
let SOURCE_TRUST_COMPILER_EXACT = prove
 (`!env cv. source_trustCompilerOk env cv <=>
   (?caps. Env_find env source_trueName=SOME(CIIndAll source_trueCvA caps)) /\
   Env_find env source_trueIntroName=SOME(CICtor source_trueIntroCvA 0 0) /\ cv=source_trustCompilerA`,
  REWRITE_TAC[SOURCE_TRUST_COMPILER_OK; SOURCE_IND_PIN_EXACT; SOURCE_CTOR_PIN_EXACT; SOURCE_MATCHES_PIN_EXACT]);;
let SOURCE_REDUCE_STORED_EXACT = prove
 (`!env c. source_reduceStoredOk env c <=> Env_find env c=SOME(CIAxiom(source_reduceOpCvA c))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_REDUCE_STORED_OK] THEN
  STRUCT_CASES_TAC(ISPEC `Env_find env c` (cases "option")) THEN
  REWRITE_TAC[distinctness "option"] THEN STRUCT_CASES_TAC(ISPEC `a:constant_info` (cases "constant_info")) THEN
  REWRITE_TAC[SOURCE_MATCHES_PIN_EXACT; injectivity "option"; injectivity "constant_info"; distinctness "constant_info"]);;
let SOURCE_REDUCE_ELEM_EXACT = prove
 (`!env c. source_reduceElemOk env c <=>
   (c=source_reduceNatName /\ Env_find env natName=SOME n_natRaw) \/
   (~(c=source_reduceNatName) /\ ?caps. Env_find env source_boolName=SOME(CIIndAll source_boolCvA caps))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_REDUCE_ELEM_OK; SOURCE_IND_PIN_EXACT] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_OF_REDUCE_AX_EXACT = prove
 (`!env cv. source_ofReduceAxOk env cv <=>
   Env_find env eqName=SOME eqCI /\ source_reduceElemOk env (source_ofReduceOp(cv_name cv)) /\
   Env_find env (source_ofReduceOp(cv_name cv))=SOME(CIAxiom(source_reduceOpCvA(source_ofReduceOp(cv_name cv)))) /\
   cv=source_ofReducePinA(cv_name cv)`,
  REWRITE_TAC[SOURCE_OF_REDUCE_AX_OK; LET_DEF; LET_END_DEF; SOURCE_EQ_PRESENT; SOURCE_REDUCE_STORED_EXACT; SOURCE_MATCHES_PIN_EXACT]);;
let source_trust_pins_theorems = [
 "SOURCE_TRUST_COMPILER_EXACT",SOURCE_TRUST_COMPILER_EXACT;
 "SOURCE_REDUCE_STORED_EXACT",SOURCE_REDUCE_STORED_EXACT;
 "SOURCE_REDUCE_ELEM_EXACT",SOURCE_REDUCE_ELEM_EXACT;
 "SOURCE_OF_REDUCE_AX_EXACT",SOURCE_OF_REDUCE_AX_EXACT];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE TRUST PINS VERIFIED] %s\n%!" name) source_trust_pins_theorems;;
