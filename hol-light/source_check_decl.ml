(* Complete source declaration dispatcher and left-to-right fold, with only
   the recognized general-block installer still an explicit implementation. *)
open Con_leche;;
open Source_inference;;
open Source_declaration_checks;;
open Source_value_install;;
open Source_axiom_stage;;
open Source_trust_stage;;
open Source_nat_definition_stage;;
open Source_inductive_stage;;
open Source_quotient_stage;;
let SOURCE_CHECK_DECL_WITH = new_recursive_definition declaration_RECURSION
 `(!checkBlock r pins env cv. source_checkDeclWith checkBlock r pins env(DeclAxiom cv)=source_checkAxiomStage r env cv) /\
  (!checkBlock r pins env cv value hint. source_checkDeclWith checkBlock r pins env(DeclDefn cv value hint)=source_checkDefnNative r pins env cv value hint) /\
  (!checkBlock r pins env cv value. source_checkDeclWith checkBlock r pins env(DeclThm cv value)=
    source_bind(source_checkConstantVal r env cv)(\unused. source_checkThmVal r env cv value)) /\
  (!checkBlock r pins env cv value. source_checkDeclWith checkBlock r pins env(DeclOpaque cv value)=source_checkOpaqueStage r env cv value) /\
  (!checkBlock r pins env kind. source_checkDeclWith checkBlock r pins env(DeclBasis kind)=source_checkBasis env kind) /\
  (!checkBlock r pins env block np. source_checkDeclWith checkBlock r pins env(DeclInd block np)=source_checkInductiveWith checkBlock r env block np) /\
  (!checkBlock r pins env kind cv. source_checkDeclWith checkBlock r pins env(DeclQuot kind cv)=source_checkQuotient env kind cv)`;;
let SOURCE_CHECK_DECL_FOLD = new_recursive_definition list_RECURSION
 `(!checkBlock r pins env. source_checkDeclFold checkBlock r pins env []=INR env) /\
  (!d ds checkBlock r pins env. source_checkDeclFold checkBlock r pins env(CONS d ds)=
    source_bind(source_checkDeclWith checkBlock r pins env d)(\next. source_checkDeclFold checkBlock r pins next ds))`;;
let SOURCE_CHECK_DECL_THEOREM_RUN = prove
 (`!checkBlock r pins env cv value out. source_checkDeclWith checkBlock r pins env(DeclThm cv value)=INR out <=>
   source_checkConstantVal r env cv=INR T /\ source_checkThmVal r env cv value=INR out`,
  REWRITE_TAC[SOURCE_CHECK_DECL_WITH;SOURCE_BIND_SUCCESS] THEN MESON_TAC[SOURCE_CHECK_CONSTANT_UNIT]);;
let SOURCE_CHECK_DECL_OPAQUE_RUN = prove
 (`!checkBlock r pins env cv value out. source_checkDeclWith checkBlock r pins env(DeclOpaque cv value)=INR out <=>
   source_checkConstantVal r env cv=INR T /\ source_checkOpaqueVal r env cv value=INR out /\
   (MEM(cv_name cv)source_reduceOpNames ==> source_checkReducePin r env out(cv_name cv)value=INR T)`,
  REWRITE_TAC[SOURCE_CHECK_DECL_WITH;SOURCE_CHECK_OPAQUE_STAGE_RUN]);;
let SOURCE_CHECK_DECL_SORRY = prove
 (`!checkBlock r pins env cv. cv_name cv=source_sorryAxName /\ source_checkConstantVal r env cv=INR T ==>
   source_checkDeclWith checkBlock r pins env(DeclAxiom cv)=INR env`,
  SIMP_TAC[SOURCE_CHECK_DECL_WITH;SOURCE_CHECK_AXIOM_SORRY]);;
let SOURCE_CHECK_DECL_FOLD_APPEND = prove
 (`!xs ys checkBlock r pins env. source_checkDeclFold checkBlock r pins env(APPEND xs ys)=
   source_bind(source_checkDeclFold checkBlock r pins env xs)(\out. source_checkDeclFold checkBlock r pins out ys)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;SOURCE_CHECK_DECL_FOLD;SOURCE_BIND_INR] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `source_checkDeclWith checkBlock r pins env h`(cases "sum")) THEN
  ASM_REWRITE_TAC[SOURCE_BIND_INL;SOURCE_BIND_INR]);;
let SOURCE_CHECK_DECL_FOLD_FIRST_ERROR = prove
 (`!checkBlock r pins env d ds err. source_checkDeclWith checkBlock r pins env d=INL err ==>
   source_checkDeclFold checkBlock r pins env(CONS d ds)=INL err`,
  SIMP_TAC[SOURCE_CHECK_DECL_FOLD;SOURCE_BIND_INL]);;
let source_check_decl_theorems = [
 "SOURCE_CHECK_DECL_THEOREM_RUN",SOURCE_CHECK_DECL_THEOREM_RUN;
 "SOURCE_CHECK_DECL_OPAQUE_RUN",SOURCE_CHECK_DECL_OPAQUE_RUN;
 "SOURCE_CHECK_DECL_SORRY",SOURCE_CHECK_DECL_SORRY;
 "SOURCE_CHECK_DECL_FOLD_APPEND",SOURCE_CHECK_DECL_FOLD_APPEND;
 "SOURCE_CHECK_DECL_FOLD_FIRST_ERROR",SOURCE_CHECK_DECL_FOLD_FIRST_ERROR];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE CHECK DECL VERIFIED] %s\n%!" name) source_check_decl_theorems;;
