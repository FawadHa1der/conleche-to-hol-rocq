(* Raw support for source inference. The support environment is distinct
   from the executing environment, so temporary formers cannot silently
   authorize new names in retained normalized domains. *)
open Con_leche;;
open Source_resolution_fields;;
let SOURCE_RESOLUTION_RESULT = new_definition
 `source_resolutionResult support(res:source_error+kexpr) <=>
   !v. res=INR v ==> source_constsResolve support v`;;
let SOURCE_RESOLUTION_TYPES = new_definition
 `source_resolutionTypes support env <=> !n ci. Env_find env n=SOME ci ==>
   source_constsResolve support(cv_type(toConstantVal ci))`;;
let SOURCE_RESOLUTION_PROJECTIONS = new_definition
 `source_resolutionProjections support env <=> !n i entry. Env_findProj env n i=SOME entry ==>
   source_constsResolve support(source_pe_body entry)`;;
let SOURCE_RESOLUTION_RESULT_CASES = prove
 (`(!support err. source_resolutionResult support(INL err)) /\
   (!support v. source_resolutionResult support(INR v) <=> source_constsResolve support v) /\
   (!support k reason. source_resolutionResult support(source_fail k reason))`,
  REWRITE_TAC[SOURCE_RESOLUTION_RESULT;SOURCE_FAIL;injectivity "sum";distinctness "sum"] THEN MESON_TAC[]);;
let SOURCE_RESOLUTION_RESULT_BIND = prove
 (`!support. !x:source_error+A. !k:A->source_error+kexpr.
   source_resolutionResult support(source_bind x k) <=>
   !a. x=INR a ==> source_resolutionResult support(k a)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:source_error+A`(cases "sum")) THEN
  REWRITE_TAC[SOURCE_BIND;SOURCE_RESOLUTION_RESULT_CASES;injectivity "sum";distinctness "sum"] THEN MESON_TAC[]);;
let SOURCE_RESOLUTION_IO_VIEW = prove
 (`!support env r. source_resolutionCalls support env r ==>
   source_resolutionCalls support env(source_ioView r)`,
  REWRITE_TAC[SOURCE_RESOLUTION_CALLS;SOURCE_IO_VIEW;SOURCE_CALL_WHNFCORE;SOURCE_CALL_WHNF;SOURCE_CALL_INFER;SOURCE_CALL_INFERIO] THEN MESON_TAC[]);;
let SOURCE_RESOLUTION_RESULT_INFER = prove
 (`!support env r d e. source_resolutionCalls support env r /\ source_constsResolve support e ==>
   source_resolutionResult support(source_call_infer r env d e)`,
  REWRITE_TAC[SOURCE_RESOLUTION_CALLS;SOURCE_RESOLUTION_RESULT] THEN MESON_TAC[]);;
let SOURCE_INFER_VARIABLE_RESOLVES = prove
 (`!support env r full d i ty. source_constsResolve support(EFVar i ty) ==>
   source_resolutionResult support(source_inferBody full r env d(EFVar i ty))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONSTS_RESOLVE;SOURCE_INFER_BODY] THEN DISCH_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_RESOLUTION_RESULT_CASES]);;
let SOURCE_INFER_CONSTANT_RESOLVES = prove
 (`!support env r full d c us. source_resolutionTypes support env ==>
   source_resolutionResult support(source_inferBody full r env d(EConst c us))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_INFER_BODY] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ci:constant_info` ASSUME_TAC)(ISPEC `Env_find env c`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_UNKNOWN_CONST;SOURCE_RESOLUTION_RESULT_BIND;SOURCE_RESOLUTION_RESULT_CASES] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[SOURCE_RESOLUTION_RESULT_CASES];
    ASM_MESON_TAC[SOURCE_RESOLVE_LEVELS;SOURCE_RESOLUTION_TYPES]]);;
let SOURCE_INFER_LITERAL_RESOLVES = prove
 (`!support env r full d lit. source_constsResolve support(ELit lit) ==>
   source_resolutionResult support(source_inferBody full r env d(ELit lit))`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `lit:kliteral`(cases "kliteral")) THEN
  REWRITE_TAC[SOURCE_CONSTS_RESOLVE;SOURCE_LITERAL_NAMES;ALL;SOURCE_INFER_BODY] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_RESOLUTION_RESULT_CASES;SOURCE_CONSTS_RESOLVE]);;
let SOURCE_INFER_ATOMIC_RESOLVES = prove
 (`(!support env r full d i. source_resolutionResult support(source_inferBody full r env d(EBVar i))) /\
   (!support env r full d u. source_resolutionResult support(source_inferBody full r env d(ESort u)))`,
  REWRITE_TAC[SOURCE_INFER_BODY;SOURCE_RESOLUTION_RESULT_CASES;SOURCE_CONSTS_RESOLVE]);;
let SOURCE_PROJECTION_RESOLVES = prove
 (`!support env sn i e te out. source_resolutionProjections support env /\
   source_constsResolve support e /\ source_constsResolve support te /\
   source_inferProjection env sn i e te=INR out ==> source_constsResolve support out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`env:kenv`;`sn:kname`;`i:num`;`e:kexpr`;`te:kexpr`;`out:kexpr`]SOURCE_PROJECTION_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `entry:proj_entry` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_TYPE_AT] THEN MATCH_MP_TAC SOURCE_RESOLVE_BULK THEN
  REWRITE_TAC[SOURCE_RESOLVE_LEVELS;ALL;SOURCE_PROJECTION_REVERSE_ALL] THEN
  ASM_MESON_TAC[SOURCE_RESOLUTION_PROJECTIONS;SOURCE_RESOLVE_ARGS]);;
let source_resolution_infer_atoms_theorems=[
 "SOURCE_RESOLUTION_RESULT_CASES",SOURCE_RESOLUTION_RESULT_CASES;
 "SOURCE_RESOLUTION_RESULT_BIND",SOURCE_RESOLUTION_RESULT_BIND;
 "SOURCE_RESOLUTION_IO_VIEW",SOURCE_RESOLUTION_IO_VIEW;
 "SOURCE_RESOLUTION_RESULT_INFER",SOURCE_RESOLUTION_RESULT_INFER;
 "SOURCE_INFER_VARIABLE_RESOLVES",SOURCE_INFER_VARIABLE_RESOLVES;
 "SOURCE_INFER_CONSTANT_RESOLVES",SOURCE_INFER_CONSTANT_RESOLVES;
 "SOURCE_INFER_LITERAL_RESOLVES",SOURCE_INFER_LITERAL_RESOLVES;
 "SOURCE_INFER_ATOMIC_RESOLVES",SOURCE_INFER_ATOMIC_RESOLVES;
 "SOURCE_PROJECTION_RESOLVES",SOURCE_PROJECTION_RESOLVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION INFER ATOMS VERIFIED] %s\n%!" name)source_resolution_infer_atoms_theorems;;
