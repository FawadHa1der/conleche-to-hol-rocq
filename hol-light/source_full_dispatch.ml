(* Actual declaration dispatch over complete table state; no block oracle. *)
open Con_leche;;
open Source_inference;;
open Source_declaration_checks;;
open Source_value_install;;
open Source_axiom_stage;;
open Source_trust_stage;;
open Source_nat_definition_stage;;
open Source_inductive_stage;;
open Source_quotient_stage;;
open Source_table_records;;
open Source_block_tail;;
let SOURCE_FULL_LIFT = new_definition
 `source_fullLift fe result=source_bind result(\env. INR(source_fullSetConsts(env_consts env)fe))`;;
let SOURCE_CHECK_FULL_INDUCTIVE = new_definition
 `source_checkFullInductive r fe block np=match source_basisPinHit block with
  SOME kind -> source_fullLift fe(source_checkBasis(source_flattenEnv fe)kind)
  | NONE -> source_bind(source_guard(source_indParamsOk np block)SourceInvalid SourceParameterMismatch)(\unused.
    match source_blockShape np block with SOME p -> source_checkBlock r fe block p
    | NONE -> source_fullLift fe(source_checkShapeless r(source_flattenEnv fe)block))`;;
let SOURCE_CHECK_FULL_DECL = new_recursive_definition declaration_RECURSION
 `(!r pins fe cv. source_checkFullDecl r pins fe(DeclAxiom cv)=source_fullLift fe(source_checkAxiomStage r(source_flattenEnv fe)cv)) /\
  (!r pins fe cv value hint. source_checkFullDecl r pins fe(DeclDefn cv value hint)=source_fullLift fe(source_checkDefnNative r pins(source_flattenEnv fe)cv value hint)) /\
  (!r pins fe cv value. source_checkFullDecl r pins fe(DeclThm cv value)=source_fullLift fe(
    source_bind(source_checkConstantVal r(source_flattenEnv fe)cv)(\unused. source_checkThmVal r(source_flattenEnv fe)cv value))) /\
  (!r pins fe cv value. source_checkFullDecl r pins fe(DeclOpaque cv value)=source_fullLift fe(source_checkOpaqueStage r(source_flattenEnv fe)cv value)) /\
  (!r pins fe kind. source_checkFullDecl r pins fe(DeclBasis kind)=source_fullLift fe(source_checkBasis(source_flattenEnv fe)kind)) /\
  (!r pins fe block np. source_checkFullDecl r pins fe(DeclInd block np)=source_checkFullInductive r fe block np) /\
  (!r pins fe kind cv. source_checkFullDecl r pins fe(DeclQuot kind cv)=source_fullLift fe(source_checkQuotient(source_flattenEnv fe)kind cv))`;;
let SOURCE_CHECK_FULL_FOLD = new_recursive_definition list_RECURSION
 `(!r pins fe. source_checkFullFold r pins fe []=INR fe) /\
  (!d ds r pins fe. source_checkFullFold r pins fe(CONS d ds)=
    source_bind(source_checkFullDecl r pins fe d)(\next. source_checkFullFold r pins next ds))`;;
let SOURCE_FULL_LIFT_SUCCESS = prove
 (`!fe result out. source_fullLift fe result=INR out <=>
   ?env. result=INR env /\ out=source_fullSetConsts(env_consts env)fe`,
  REWRITE_TAC[SOURCE_FULL_LIFT;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_FULL_LIFT_ERROR = prove
 (`!fe (result:source_error+kenv) err. source_fullLift fe result=INL err <=> result=INL err`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `result:source_error+kenv`(cases "sum")) THEN
  REWRITE_TAC[SOURCE_FULL_LIFT;SOURCE_BIND_INL;SOURCE_BIND_INR;distinctness "sum";injectivity "sum"]);;
let SOURCE_FULL_LIFT_TABLES = prove
 (`!fe result out. source_fullLift fe result=INR out ==> source_fullTables out=source_fullTables fe`,
  REWRITE_TAC[SOURCE_FULL_LIFT_SUCCESS] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FULL_SET_CONSTS;SOURCE_FULL_TABLES]);;
let SOURCE_FULL_LIFT_REFINEMENT = prove
 (`!fe env. env_tables env=env_tables(source_flattenEnv fe) ==>
   source_flattenEnv(source_fullSetConsts(env_consts env)fe)=env`,
  GEN_TAC THEN MATCH_MP_TAC kenv_INDUCT THEN REWRITE_TAC[SOURCE_FLATTEN_SET_CONSTS;env_consts;env_tables] THEN MESON_TAC[]);;
let SOURCE_FULL_INDUCTIVE_RUN = prove
 (`!r fe block np out. source_checkFullInductive r fe block np=INR out <=>
   (?kind. source_basisPinHit block=SOME kind /\ source_fullLift fe(source_checkBasis(source_flattenEnv fe)kind)=INR out) \/
   (source_basisPinHit block=NONE /\ source_indParamsOk np block /\
     ?p. source_blockShape np block=SOME p /\ source_checkBlock r fe block p=INR out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_INDUCTIVE] THEN STRUCT_CASES_TAC(ISPEC `source_basisPinHit block`(cases "option")) THEN
  ASM_REWRITE_TAC[distinctness "option";injectivity "option";SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN] THENL
   [STRUCT_CASES_TAC(ISPEC `source_blockShape np block`(cases "option")) THEN
    ASM_REWRITE_TAC[distinctness "option";injectivity "option";SOURCE_FULL_LIFT_SUCCESS;SOURCE_SHAPELESS_NEVER] THEN MESON_TAC[];
    MESON_TAC[]]);;
let SOURCE_FULL_INDUCTIVE_BASIS_FIRST = prove
 (`!r fe block np kind. source_basisPinHit block=SOME kind ==>
   source_checkFullInductive r fe block np=source_fullLift fe(source_checkBasis(source_flattenEnv fe)kind)`,
  SIMP_TAC[SOURCE_CHECK_FULL_INDUCTIVE]);;
let SOURCE_FULL_FOLD_APPEND = prove
 (`!xs ys r pins fe. source_checkFullFold r pins fe(APPEND xs ys)=
   source_bind(source_checkFullFold r pins fe xs)(\out. source_checkFullFold r pins out ys)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_INR] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `source_checkFullDecl r pins fe h`(cases "sum")) THEN
  ASM_REWRITE_TAC[SOURCE_BIND_INL;SOURCE_BIND_INR]);;
let SOURCE_FULL_FOLD_FIRST_ERROR = prove
 (`!r pins fe d ds err. source_checkFullDecl r pins fe d=INL err ==>
   source_checkFullFold r pins fe(CONS d ds)=INL err`,
  SIMP_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_INL]);;
let source_full_dispatch_theorems = [
 "SOURCE_FULL_LIFT_SUCCESS",SOURCE_FULL_LIFT_SUCCESS;
 "SOURCE_FULL_LIFT_ERROR",SOURCE_FULL_LIFT_ERROR;
 "SOURCE_FULL_LIFT_TABLES",SOURCE_FULL_LIFT_TABLES;
 "SOURCE_FULL_LIFT_REFINEMENT",SOURCE_FULL_LIFT_REFINEMENT;
 "SOURCE_FULL_INDUCTIVE_RUN",SOURCE_FULL_INDUCTIVE_RUN;
 "SOURCE_FULL_INDUCTIVE_BASIS_FIRST",SOURCE_FULL_INDUCTIVE_BASIS_FIRST;
 "SOURCE_FULL_FOLD_APPEND",SOURCE_FULL_FOLD_APPEND;
 "SOURCE_FULL_FOLD_FIRST_ERROR",SOURCE_FULL_FOLD_FIRST_ERROR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FULL DISPATCH VERIFIED] %s\n%!" name)source_full_dispatch_theorems;;
