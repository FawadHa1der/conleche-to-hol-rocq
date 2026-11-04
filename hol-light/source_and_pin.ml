(* The source's And recognition guard. The matching block still goes through
   the ordinary inductive installer; this file does not install a substitute. *)
open Con_leche;;
open Source_major;;
open Source_canon_info;;
let SOURCE_AND_INTRO_NAME = new_definition
 `source_andIntroName=NStr source_andName [105;110;116;114;111]`;;
let SOURCE_AND_REC_NAME = new_definition
 `source_andRecName=NStr source_andName [114;101;99]`;;
let SOURCE_AND_RAW = new_definition
 `source_andRaw=CIIndAll(MK_constant_val source_andName [] (EForall (ESort LZero)(EForall (ESort LZero)(ESort LZero))))
   (MK_ind_caps F NAnon 0 0 F 0 F (SOME []) [source_andName] 2 [source_andIntroName])`;;
let SOURCE_AND_INTRO_RAW = new_definition
 `source_andIntroRaw=CICtor(MK_constant_val source_andIntroName []
   (EForall (ESort LZero)(EForall (ESort LZero)(EForall (EBVar 1)(EForall (EBVar 1)
      (q_ap2 (EConst source_andName []) (EBVar 3)(EBVar 2))))))) 2 2`;;
let SOURCE_AND_REC_MOTIVE = new_definition
 `source_andRecMotive=EForall (q_ap2 (EConst source_andName [])(EBVar 1)(EBVar 0))(ESort(LParam uParamName))`;;
let SOURCE_AND_REC_MINOR = new_definition
 `source_andRecMinor=EForall (EBVar 2)(EForall (EBVar 2)
   (EApp (EBVar 2)(EApp(q_ap3 (EConst source_andIntroName [])(EBVar 4)(EBVar 3)(EBVar 1))(EBVar 0))))`;;
let SOURCE_AND_REC_RAW = new_definition
 `source_andRecRaw=CIRec(MK_constant_val source_andRecName [uParamName]
   (EForall (ESort LZero)(EForall (ESort LZero)(EForall source_andRecMotive(EForall source_andRecMinor
     (EForall (q_ap2 (EConst source_andName [])(EBVar 3)(EBVar 2))(EApp (EBVar 2)(EBVar 0)))))))) 4 4
   [MK_rec_rule source_andIntroName 2
     (ELam (ESort LZero)(ELam (ESort LZero)(ELam source_andRecMotive(ELam source_andRecMinor
       (ELam (EBVar 3)(ELam (EBVar 3)(q_ap2 (EBVar 2)(EBVar 1)(EBVar 0))))))))]`;;
let SOURCE_AND_PIN = new_definition `source_andPin=[source_andRaw;source_andIntroRaw;source_andRecRaw]`;;
let SOURCE_AND_PIN_NAMES = new_definition `source_andPinNames=[source_andName;source_andIntroName;source_andRecName]`;;
let SOURCE_AND_PIN_OK = new_recursive_definition declaration_RECURSION
 `(!cv. source_andPinOk(DeclAxiom cv) <=> ~MEM(cv_name cv)source_andPinNames) /\
  (!cv v h. source_andPinOk(DeclDefn cv v h) <=> ~MEM(cv_name cv)source_andPinNames) /\
  (!cv v. source_andPinOk(DeclThm cv v) <=> ~MEM(cv_name cv)source_andPinNames) /\
  (!cv v. source_andPinOk(DeclOpaque cv v) <=> ~MEM(cv_name cv)source_andPinNames) /\
  (!k. source_andPinOk(DeclBasis k) <=> T) /\
  (!block np. source_andPinOk(DeclInd block np) <=> ALL (\ci. ~MEM(ci_name ci)source_andPinNames)block \/
    np=2 /\ source_canonListFast block source_andPin) /\
  (!k cv. source_andPinOk(DeclQuot k cv) <=> ~MEM(cv_name cv)source_andPinNames)`;;
let SOURCE_AND_PIN_NAMES_EXACT = prove
 (`MAP ci_name source_andPin=source_andPinNames`,
  REWRITE_TAC[SOURCE_AND_PIN; SOURCE_AND_PIN_NAMES; MAP; SOURCE_AND_RAW; SOURCE_AND_INTRO_RAW; SOURCE_AND_REC_RAW;
    ci_name; toConstantVal; cv_name]);;
let SOURCE_AND_PIN_SELF = prove
 (`source_andPinOk(DeclInd source_andPin 2)`,
  REWRITE_TAC[SOURCE_AND_PIN_OK; SOURCE_CANON_LIST_FAST_EXACT]);;
let SOURCE_AND_PIN_PARAMETERS = prove
 (`!np. source_andPinOk(DeclInd source_andPin np) <=> np=2`,
  REWRITE_TAC[SOURCE_AND_PIN_OK; SOURCE_CANON_LIST_FAST_EXACT; SOURCE_AND_PIN; ALL;
    SOURCE_AND_PIN_NAMES; SOURCE_AND_RAW; ci_name; toConstantVal; cv_name; MEM]);;
let SOURCE_AND_PIN_CLAIMED = prove
 (`!block np ci. source_andPinOk(DeclInd block np) /\ MEM ci block /\ MEM(ci_name ci)source_andPinNames ==>
   np=2 /\ MAP source_canonInfo block=MAP source_canonInfo source_andPin`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_AND_PIN_OK; GSYM ALL_MEM; SOURCE_CANON_LIST_FAST_EXACT] THEN MESON_TAC[]);;
let SOURCE_AND_PIN_AXIOM_REJECTED = prove
 (`!cv. MEM(cv_name cv)source_andPinNames ==> ~source_andPinOk(DeclAxiom cv)`,
  REWRITE_TAC[SOURCE_AND_PIN_OK]);;
let source_and_pin_theorems = [
 "SOURCE_AND_PIN_NAMES_EXACT",SOURCE_AND_PIN_NAMES_EXACT;
 "SOURCE_AND_PIN_SELF",SOURCE_AND_PIN_SELF;
 "SOURCE_AND_PIN_PARAMETERS",SOURCE_AND_PIN_PARAMETERS;
 "SOURCE_AND_PIN_CLAIMED",SOURCE_AND_PIN_CLAIMED;
 "SOURCE_AND_PIN_AXIOM_REJECTED",SOURCE_AND_PIN_AXIOM_REJECTED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE AND PIN VERIFIED] %s\n%!" name) source_and_pin_theorems;;
