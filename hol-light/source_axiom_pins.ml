(* Exact StdAxioms.lean shapes. These are recognition predicates, not semantic
   axioms: the stored recursor interfaces must subsequently justify the values. *)
open Con_leche;;
let SOURCE_PROPEXT_NAME = new_definition `source_propextName=NStr NAnon [112;114;111;112;101;120;116]`;;
let SOURCE_CHOICE_NAME = new_definition `source_choiceName=NStr(NStr NAnon [67;108;97;115;115;105;99;97;108])[99;104;111;105;99;101]`;;
let SOURCE_IFF_NAME = new_definition `source_iffName=NStr NAnon [73;102;102]`;;
let SOURCE_IFF_INTRO_NAME = new_definition `source_iffIntroName=NStr source_iffName [105;110;116;114;111]`;;
let SOURCE_IFF_REC_NAME = new_definition `source_iffRecName=NStr source_iffName [114;101;99]`;;
let SOURCE_NONEMPTY_NAME = new_definition `source_nonemptyName=NStr NAnon [78;111;110;101;109;112;116;121]`;;
let SOURCE_NONEMPTY_INTRO_NAME = new_definition `source_nonemptyIntroName=NStr source_nonemptyName [105;110;116;114;111]`;;
let SOURCE_NONEMPTY_REC_NAME = new_definition `source_nonemptyRecName=NStr source_nonemptyName [114;101;99]`;;
let SOURCE_MATCHES_PIN = new_definition
 `source_matchesPin cv pin <=> cv_name cv=cv_name pin /\ cv_lparams cv=cv_lparams pin /\ cv_type cv=cv_type pin`;;
let SOURCE_IFF_A = new_definition
 `source_iffA=CIIndAll(MK_constant_val source_iffName [] (EForall (ESort LZero)(EForall (ESort LZero)(ESort LZero))))defaultIndCaps`;;
let SOURCE_IFF_INTRO_A = new_definition
 `source_iffIntroA=CICtor(MK_constant_val source_iffIntroName []
   (EForall (ESort LZero)(EForall (ESort LZero)(EForall (EForall (EBVar 1)(EBVar 1))
    (EForall (EForall (EBVar 1)(EBVar 3))(q_ap2 (EConst source_iffName [])(EBVar 3)(EBVar 2))))))) 2 2`;;
let SOURCE_IFF_REC_INTRO = new_definition
 `source_iffRecIntro=EForall (EForall (EBVar 2)(EBVar 2))(EForall (EForall (EBVar 2)(EBVar 4))
   (EApp (EBVar 2)(EApp(q_ap3 (EConst source_iffIntroName [])(EBVar 4)(EBVar 3)(EBVar 1))(EBVar 0))))`;;
let SOURCE_IFF_REC_A = new_definition
 `source_iffRecA=CIRec(MK_constant_val source_iffRecName [uParamName]
  (EForall (ESort LZero)(EForall (ESort LZero)
   (EForall (EForall (q_ap2 (EConst source_iffName [])(EBVar 1)(EBVar 0))(ESort(LParam uParamName)))
    (EForall source_iffRecIntro(EForall (q_ap2 (EConst source_iffName [])(EBVar 3)(EBVar 2))(EApp (EBVar 2)(EBVar 0)))))))) 4 4 []`;;
let SOURCE_PROPEXT_A = new_definition
 `source_propextA=MK_constant_val source_propextName []
   (EForall (ESort LZero)(EForall (ESort LZero)(EForall (q_ap2 (EConst source_iffName [])(EBVar 1)(EBVar 0))
     (q_ap3 (EConst eqName [LSucc LZero])(ESort LZero)(EBVar 2)(EBVar 1)))))`;;
let SOURCE_NONEMPTY_A = new_definition
 `source_nonemptyA=CIIndAll(MK_constant_val source_nonemptyName [uParamName]
   (EForall (ESort(LParam uParamName))(ESort LZero)))defaultIndCaps`;;
let SOURCE_NONEMPTY_INTRO_A = new_definition
 `source_nonemptyIntroA=CICtor(MK_constant_val source_nonemptyIntroName [uParamName]
   (EForall (ESort(LParam uParamName))(EForall (EBVar 0)(EApp (EConst source_nonemptyName [LParam uParamName])(EBVar 1))))) 1 1`;;
let SOURCE_NONEMPTY_REC_A = new_definition
 `source_nonemptyRecA=CIRec(MK_constant_val source_nonemptyRecName [uParamName]
   (EForall (ESort(LParam uParamName))
    (EForall (EForall (EApp (EConst source_nonemptyName [LParam uParamName])(EBVar 0))(ESort LZero))
     (EForall (EForall (EBVar 1)(EApp (EBVar 1)(q_ap2 (EConst source_nonemptyIntroName [LParam uParamName])(EBVar 2)(EBVar 0))))
      (EForall (EApp (EConst source_nonemptyName [LParam uParamName])(EBVar 2))(EApp (EBVar 2)(EBVar 0))))))) 3 3 []`;;
let SOURCE_CHOICE_A = new_definition
 `source_choiceA=MK_constant_val source_choiceName [uParamName]
   (EForall (ESort(LParam uParamName))(EForall (EApp (EConst source_nonemptyName [LParam uParamName])(EBVar 0))(EBVar 1)))`;;
let SOURCE_IND_PIN = new_definition
 `source_indPin opt pin <=> match opt with SOME(CIIndAll cv caps) -> source_matchesPin cv pin | _ -> F`;;
let SOURCE_CTOR_PIN = new_definition
 `source_ctorPin opt np nf pin <=> match opt with SOME(CICtor cv np' nf') -> np'=np /\ nf'=nf /\ source_matchesPin cv pin | _ -> F`;;
let SOURCE_REC_PIN = new_definition
 `source_recPin opt mi rp pin <=> match opt with SOME(CIRec cv mi' rp' rules) -> mi'=mi /\ rp'=rp /\ source_matchesPin cv pin | _ -> F`;;
let SOURCE_EQ_PRESENT = new_definition `source_eqPresent env <=> Env_find env eqName=SOME eqCI`;;
let SOURCE_STD_AXIOM_OK = new_definition
 `source_stdAxiomOk env cv <=> if cv_name cv=source_propextName then
   source_eqPresent env /\ source_indPin (Env_find env source_iffName)(toConstantVal source_iffA) /\
   source_ctorPin (Env_find env source_iffIntroName) 2 2 (toConstantVal source_iffIntroA) /\
   source_recPin (Env_find env source_iffRecName) 4 4 (toConstantVal source_iffRecA) /\ source_matchesPin cv source_propextA
   else if cv_name cv=source_choiceName then
   source_indPin (Env_find env source_nonemptyName)(toConstantVal source_nonemptyA) /\
   source_ctorPin (Env_find env source_nonemptyIntroName) 1 1 (toConstantVal source_nonemptyIntroA) /\
   source_recPin (Env_find env source_nonemptyRecName) 3 3 (toConstantVal source_nonemptyRecA) /\ source_matchesPin cv source_choiceA
   else F`;;
let SOURCE_MATCHES_PIN_EXACT = prove
 (`!cv pin. source_matchesPin cv pin <=> cv=pin`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cv:constant_val` (cases "constant_val")) THEN
  STRUCT_CASES_TAC(ISPEC `pin:constant_val` (cases "constant_val")) THEN
  REWRITE_TAC[SOURCE_MATCHES_PIN; cv_name; cv_lparams; cv_type; injectivity "constant_val"]);;
let SOURCE_IND_PIN_EXACT = prove
 (`!opt pin. source_indPin opt pin <=> ?caps. opt=SOME(CIIndAll pin caps)`,
  MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[SOURCE_IND_PIN; distinctness "option"] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `a:constant_info` (cases "constant_info")) THEN
  REWRITE_TAC[SOURCE_IND_PIN; SOURCE_MATCHES_PIN_EXACT; injectivity "option"; injectivity "constant_info";
    distinctness "constant_info"] THEN MESON_TAC[]);;
let SOURCE_CTOR_PIN_EXACT = prove
 (`!opt np nf pin. source_ctorPin opt np nf pin <=> opt=SOME(CICtor pin np nf)`,
  MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[SOURCE_CTOR_PIN; distinctness "option"] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `a:constant_info` (cases "constant_info")) THEN
  REWRITE_TAC[SOURCE_CTOR_PIN; SOURCE_MATCHES_PIN_EXACT; injectivity "option"; injectivity "constant_info";
    distinctness "constant_info"] THEN MESON_TAC[]);;
let SOURCE_REC_PIN_EXACT = prove
 (`!opt mi rp pin. source_recPin opt mi rp pin <=> ?rules. opt=SOME(CIRec pin mi rp rules)`,
  MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[SOURCE_REC_PIN; distinctness "option"] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `a:constant_info` (cases "constant_info")) THEN
  REWRITE_TAC[SOURCE_REC_PIN; SOURCE_MATCHES_PIN_EXACT; injectivity "option"; injectivity "constant_info";
    distinctness "constant_info"] THEN MESON_TAC[]);;
let SOURCE_STD_AXIOM_TYPE = prove
 (`!env cv. source_stdAxiomOk env cv ==> cv=source_propextA \/ cv=source_choiceA`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_STD_AXIOM_OK] THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_MATCHES_PIN_EXACT] THEN MESON_TAC[]);;
let SOURCE_STD_AXIOM_OTHER = prove
 (`!env cv. ~(cv_name cv=source_propextName) /\ ~(cv_name cv=source_choiceName) ==> ~source_stdAxiomOk env cv`,
  SIMP_TAC[SOURCE_STD_AXIOM_OK]);;
let source_axiom_pins_theorems = [
 "SOURCE_MATCHES_PIN_EXACT",SOURCE_MATCHES_PIN_EXACT;
 "SOURCE_IND_PIN_EXACT",SOURCE_IND_PIN_EXACT;
 "SOURCE_CTOR_PIN_EXACT",SOURCE_CTOR_PIN_EXACT;
 "SOURCE_REC_PIN_EXACT",SOURCE_REC_PIN_EXACT;
 "SOURCE_STD_AXIOM_TYPE",SOURCE_STD_AXIOM_TYPE;
 "SOURCE_STD_AXIOM_OTHER",SOURCE_STD_AXIOM_OTHER];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE AXIOM PINS VERIFIED] %s\n%!" name) source_axiom_pins_theorems;;
