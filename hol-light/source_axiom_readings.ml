(* Interpret the exact accepted constructor and recursor signatures. All
   substitutions here list the complete parameter list of the pinned record. *)
open Con_leche;;
open Source_axiom_pins;;
open Source_propext_values;;
open Source_choice_values;;
let SOURCE_AXIOM_HEAD = new_definition
 `source_axiomHead S cval env phi n us=interp S cval env (EConst n us)phi (\i. st_empty S)`;;
let SOURCE_AXIOM_HEAD_RHO = prove
 (`!S cval env phi rho n us. interp S cval env (EConst n us)phi rho=source_axiomHead S cval env phi n us`,
  REWRITE_TAC[SOURCE_AXIOM_HEAD; interp]);;
let source_axiom_read_rewrites = [SOURCE_AXIOM_HEAD; toConstantVal; cv_type; cv_lparams;
  q_ap3; q_ap2; instL; MAP; LEVEL_SUBST; LEVEL_SUBST_GO; LEVEL_SUBST_HEAD; interp; LEVEL_EVAL;
  num_CONV `4`; num_CONV `3`; num_CONV `2`; ONE; vpush];;
let SOURCE_IFF_INTRO_READING = prove
 (`!S cval env phi rho. interp S cval env (cv_type(toConstantVal source_iffIntroA))phi rho=
   source_iffIntroType S (source_axiomHead S cval env phi source_iffName [])`,
  REWRITE_TAC(source_axiom_read_rewrites @ [SOURCE_IFF_INTRO_A; SOURCE_IFF_INTRO_TYPE; SOURCE_IFF_VALUE]));;
let SOURCE_IFF_INTRO_INSTANCE = prove
 (`instL [] [] (cv_type(toConstantVal source_iffIntroA))=cv_type(toConstantVal source_iffIntroA)`,
  REWRITE_TAC(source_axiom_read_rewrites @ [SOURCE_IFF_INTRO_A]));;
let SOURCE_IFF_REC_READING = prove
 (`!S cval env phi rho. interp S cval env
   (instL [uParamName] [LZero](cv_type(toConstantVal source_iffRecA)))phi rho=
   source_iffRecType S (source_axiomHead S cval env phi source_iffName [])
    (source_axiomHead S cval env phi source_iffIntroName [])`,
  REWRITE_TAC(source_axiom_read_rewrites @ [SOURCE_IFF_REC_A; SOURCE_IFF_REC_INTRO;
    SOURCE_IFF_REC_TYPE; SOURCE_IFF_MINOR_TYPE; SOURCE_IFF_VALUE; SOURCE_IFF_INTRO_VALUE]));;
let SOURCE_NONEMPTY_INTRO_READING = prove
 (`!S cval env phi rho. interp S cval env
   (instL [uParamName] [LParam uParamName](cv_type(toConstantVal source_nonemptyIntroA)))phi rho=
   source_nonemptyIntroType S (source_axiomHead S cval env phi source_nonemptyName [LParam uParamName])(phi uParamName)`,
  REWRITE_TAC(source_axiom_read_rewrites @ [SOURCE_NONEMPTY_INTRO_A; SOURCE_NONEMPTY_INTRO_TYPE]));;
let SOURCE_NONEMPTY_REC_READING = prove
 (`!S cval env phi rho. interp S cval env
   (instL [uParamName] [LParam uParamName](cv_type(toConstantVal source_nonemptyRecA)))phi rho=
   source_nonemptyRecType S (source_axiomHead S cval env phi source_nonemptyName [LParam uParamName])
    (source_axiomHead S cval env phi source_nonemptyIntroName [LParam uParamName])(phi uParamName)`,
  REWRITE_TAC(source_axiom_read_rewrites @ [SOURCE_NONEMPTY_REC_A; SOURCE_NONEMPTY_REC_TYPE; SOURCE_NONEMPTY_MINOR_TYPE]));;
let SOURCE_CHOICE_READING = prove
 (`!S cval env phi rho. interp S cval env (cv_type source_choiceA)phi rho=
   source_choiceType S (source_axiomHead S cval env phi source_nonemptyName [LParam uParamName])(phi uParamName)`,
  REWRITE_TAC(source_axiom_read_rewrites @ [SOURCE_CHOICE_A; SOURCE_CHOICE_TYPE]));;
let source_axiom_readings_theorems = [
 "SOURCE_AXIOM_HEAD_RHO",SOURCE_AXIOM_HEAD_RHO;
 "SOURCE_IFF_INTRO_READING",SOURCE_IFF_INTRO_READING;
 "SOURCE_IFF_INTRO_INSTANCE",SOURCE_IFF_INTRO_INSTANCE;
 "SOURCE_IFF_REC_READING",SOURCE_IFF_REC_READING;
 "SOURCE_NONEMPTY_INTRO_READING",SOURCE_NONEMPTY_INTRO_READING;
 "SOURCE_NONEMPTY_REC_READING",SOURCE_NONEMPTY_REC_READING;
 "SOURCE_CHOICE_READING",SOURCE_CHOICE_READING];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE AXIOM READINGS VERIFIED] %s\n%!" name) source_axiom_readings_theorems;;
