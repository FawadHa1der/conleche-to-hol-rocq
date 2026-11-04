(* The exact axiom arm of Kernel/CheckDecl.lean. Quot.sound precedes the
   common checks; sorryAx passes those checks and installs nothing. *)
open Con_leche;;
open Source_inference;;
open Source_declaration_checks;;
open Source_quotient_stage;;
open Source_axiom_pins;;
open Source_trust_pins;;
open Source_trust_stage;;
let SOURCE_CHECK_AXIOM_AFTER = new_definition
 `source_checkAxiomAfter env cv =
   if source_stdAxiomOk env cv then INR(MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env))
   else if cv_name cv=source_trustCompilerName then
     if source_trustCompilerOk env cv then INR(MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env))
     else source_fail SourceUnsupported SourceCoreReductionUnsupported
   else if cv_name cv=source_ofReduceNatName \/ cv_name cv=source_ofReduceBoolName then
     if source_ofReduceAxOk env cv then INR(MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env))
     else source_fail SourceUnsupported SourceCoreReductionUnsupported
   else if cv_name cv=source_propextName \/ cv_name cv=source_choiceName then
     source_fail SourceUnsupported SourceCoreReductionUnsupported
   else if cv_name cv=source_sorryAxName then INR env
   else source_fail SourceUnsupported SourceCoreReductionUnsupported`;;
let SOURCE_CHECK_AXIOM_STAGE = new_definition
 `source_checkAxiomStage r env cv = if cv_name cv=quotSoundName then source_checkQuotientSound env cv
   else source_bind(source_checkConstantVal r env cv)(\unused. source_checkAxiomAfter env cv)`;;
let SOURCE_CHECK_AXIOM_AFTER_RUN = prove
 (`!env cv out. source_checkAxiomAfter env cv=INR out <=>
   (source_stdAxiomOk env cv /\ out=MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env)) \/
   (~source_stdAxiomOk env cv /\ cv_name cv=source_trustCompilerName /\ source_trustCompilerOk env cv /\
    out=MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env)) \/
   (~source_stdAxiomOk env cv /\ ~(cv_name cv=source_trustCompilerName) /\
    (cv_name cv=source_ofReduceNatName \/ cv_name cv=source_ofReduceBoolName) /\ source_ofReduceAxOk env cv /\
    out=MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env)) \/
   (~source_stdAxiomOk env cv /\ ~(cv_name cv=source_trustCompilerName) /\
    ~(cv_name cv=source_ofReduceNatName \/ cv_name cv=source_ofReduceBoolName) /\
    ~(cv_name cv=source_propextName \/ cv_name cv=source_choiceName) /\ cv_name cv=source_sorryAxName /\ out=env)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_AXIOM_AFTER] THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FAIL; distinctness "sum"; injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_CHECK_AXIOM_STAGE_RUN = prove
 (`!r env cv out. source_checkAxiomStage r env cv=INR out <=>
   (cv_name cv=quotSoundName /\ source_checkQuotientSound env cv=INR out) \/
   (~(cv_name cv=quotSoundName) /\ source_checkConstantVal r env cv=INR T /\ source_checkAxiomAfter env cv=INR out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_AXIOM_STAGE] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN MESON_TAC[SOURCE_CHECK_CONSTANT_UNIT]);;
let SOURCE_CHECK_AXIOM_QUOT_FIRST = prove
 (`!r env cv. cv_name cv=quotSoundName ==> source_checkAxiomStage r env cv=source_checkQuotientSound env cv`,
  SIMP_TAC[SOURCE_CHECK_AXIOM_STAGE]);;
let SOURCE_CHECK_AXIOM_COMMON_ERROR = prove
 (`!r env cv err. ~(cv_name cv=quotSoundName) /\ source_checkConstantVal r env cv=INL err ==>
   source_checkAxiomStage r env cv=INL err`,
  SIMP_TAC[SOURCE_CHECK_AXIOM_STAGE; SOURCE_BIND_INL]);;
let SOURCE_CHECK_AXIOM_SORRY = prove
 (`!r env cv. cv_name cv=source_sorryAxName /\ source_checkConstantVal r env cv=INR T ==>
   source_checkAxiomStage r env cv=INR env`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_CHECK_AXIOM_STAGE; SOURCE_CHECK_AXIOM_AFTER;
    SOURCE_BIND_INR; SOURCE_STD_AXIOM_OK; SOURCE_SORRY_NAME; quotSoundName; SOURCE_TRUST_COMPILER_NAME;
    SOURCE_OF_REDUCE_NAT_NAME; SOURCE_OF_REDUCE_BOOL_NAME; SOURCE_PROPEXT_NAME; SOURCE_CHOICE_NAME;
    injectivity "kname"; distinctness "kname"; CONS_11; ARITH_EQ]);;
let SOURCE_CHECK_AXIOM_UNKNOWN = prove
 (`!r env cv. ~(cv_name cv=quotSoundName) /\ source_checkConstantVal r env cv=INR T /\
   ~source_stdAxiomOk env cv /\ ~(cv_name cv=source_trustCompilerName) /\
   ~(cv_name cv=source_ofReduceNatName \/ cv_name cv=source_ofReduceBoolName) /\
   ~(cv_name cv=source_sorryAxName) ==>
   source_checkAxiomStage r env cv=source_fail SourceUnsupported SourceCoreReductionUnsupported`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_CHECK_AXIOM_STAGE; SOURCE_BIND_INR; SOURCE_CHECK_AXIOM_AFTER] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;
let source_axiom_stage_theorems = [
 "SOURCE_CHECK_AXIOM_AFTER_RUN",SOURCE_CHECK_AXIOM_AFTER_RUN;
 "SOURCE_CHECK_AXIOM_STAGE_RUN",SOURCE_CHECK_AXIOM_STAGE_RUN;
 "SOURCE_CHECK_AXIOM_QUOT_FIRST",SOURCE_CHECK_AXIOM_QUOT_FIRST;
 "SOURCE_CHECK_AXIOM_COMMON_ERROR",SOURCE_CHECK_AXIOM_COMMON_ERROR;
 "SOURCE_CHECK_AXIOM_SORRY",SOURCE_CHECK_AXIOM_SORRY;
 "SOURCE_CHECK_AXIOM_UNKNOWN",SOURCE_CHECK_AXIOM_UNKNOWN];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE AXIOM STAGE VERIFIED] %s\n%!" name) source_axiom_stage_theorems;;
