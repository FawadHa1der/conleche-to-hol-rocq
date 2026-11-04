(* Exact inductive dispatch and error order. The recognized-block installer
   is an explicit argument until its full operational port is connected. *)
open Con_leche;;
open Source_inference;;
open Source_declaration_checks;;
open Source_basis_stage;;
open Source_pins;;
open Source_block_parts;;
let SOURCE_CHECK_SHAPELESS_FORMERS = new_recursive_definition list_RECURSION
 `(!r env. source_checkShapelessFormers r env []=INR T) /\
  (!ci rest r env. source_checkShapelessFormers r env(CONS ci rest)=
   source_bind(match ci with CIIndAll cv caps -> source_checkConstantVal r env cv | _ -> INR T)
    (\unused. source_checkShapelessFormers r env rest))`;;
let SOURCE_CHECK_SHAPELESS = new_definition
 `source_checkShapeless r env block=source_bind(source_checkShapelessFormers r env block)
   (\unused. (source_fail SourceUnsupported SourceFormerTelescope:source_error+kenv))`;;
let SOURCE_CHECK_INDUCTIVE_WITH = new_definition
 `source_checkInductiveWith checkBlock r env block np=match source_basisPinHit block with
  SOME kind -> source_checkBasis env kind
  | NONE -> source_bind(source_guard(source_indParamsOk np block)SourceInvalid SourceParameterMismatch)(\unused.
    match source_blockShape np block with SOME p -> checkBlock r env block p | NONE -> source_checkShapeless r env block)`;;
let SOURCE_SHAPELESS_NEVER = prove
 (`!r env block out. ~(source_checkShapeless r env block=INR out)`,
  REWRITE_TAC[SOURCE_CHECK_SHAPELESS;SOURCE_BIND_SUCCESS;SOURCE_FAIL;distinctness "sum"]);;
let SOURCE_SHAPELESS_FORMER_ERROR = prove
 (`!r env cv caps rest err. source_checkConstantVal r env cv=INL err ==>
   source_checkShapeless r env(CONS(CIIndAll cv caps)rest)=INL err`,
  SIMP_TAC[SOURCE_CHECK_SHAPELESS;SOURCE_CHECK_SHAPELESS_FORMERS;SOURCE_BIND_INL]);;
let SOURCE_INDUCTIVE_BASIS_FIRST = prove
 (`!checkBlock r env block np kind. source_basisPinHit block=SOME kind ==>
   source_checkInductiveWith checkBlock r env block np=source_checkBasis env kind`,
  SIMP_TAC[SOURCE_CHECK_INDUCTIVE_WITH]);;
let SOURCE_INDUCTIVE_PARAMETER_ERROR = prove
 (`!checkBlock r env block np. source_basisPinHit block=NONE /\ ~source_indParamsOk np block ==>
   source_checkInductiveWith checkBlock r env block np=source_fail SourceInvalid SourceParameterMismatch`,
  SIMP_TAC[SOURCE_CHECK_INDUCTIVE_WITH;SOURCE_GUARD;SOURCE_BIND_INL;SOURCE_FAIL]);;
let SOURCE_INDUCTIVE_WITH_RUN = prove
 (`!checkBlock r env block np out. source_checkInductiveWith checkBlock r env block np=INR out <=>
   (?kind. source_basisPinHit block=SOME kind /\ source_checkBasis env kind=INR out) \/
   (source_basisPinHit block=NONE /\ source_indParamsOk np block /\
     ?p. source_blockShape np block=SOME p /\ checkBlock r env block p=INR out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_INDUCTIVE_WITH] THEN STRUCT_CASES_TAC(ISPEC `source_basisPinHit block`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_CHECK_INDUCTIVE_WITH;distinctness "option";injectivity "option";
    SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN] THENL
   [STRUCT_CASES_TAC(ISPEC `source_blockShape np block`(cases "option")) THEN
    ASM_REWRITE_TAC[distinctness "option";injectivity "option";SOURCE_SHAPELESS_NEVER] THEN MESON_TAC[];
    MESON_TAC[]]);;
let source_inductive_stage_theorems = [
 "SOURCE_SHAPELESS_NEVER",SOURCE_SHAPELESS_NEVER;
 "SOURCE_SHAPELESS_FORMER_ERROR",SOURCE_SHAPELESS_FORMER_ERROR;
 "SOURCE_INDUCTIVE_BASIS_FIRST",SOURCE_INDUCTIVE_BASIS_FIRST;
 "SOURCE_INDUCTIVE_PARAMETER_ERROR",SOURCE_INDUCTIVE_PARAMETER_ERROR;
 "SOURCE_INDUCTIVE_WITH_RUN",SOURCE_INDUCTIVE_WITH_RUN];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE INDUCTIVE STAGE VERIFIED] %s\n%!" name) source_inductive_stage_theorems;;
