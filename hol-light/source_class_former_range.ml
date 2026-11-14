(* Exact original former signatures have no free variables, including the
   source default for an out-of-range own-member lookup. *)
open Con_leche;;
open Source_class_signature_closure;;
open Source_class_input_closure;;
let SOURCE_CLASS_FORMER_TY_RANGE = prove
 (`!env cvs m ty. source_envScoped env /\
   ALL(\cv. source_fvarRange(cv_type cv)=0)cvs /\
   source_classFormerTy env cvs m=INR ty ==> source_fvarRange ty=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c ci. Env_find env c=SOME ci ==> source_fvarRange(cv_type(toConstantVal ci))=0` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SCOPE_DECLARATION;SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  UNDISCH_TAC `source_classFormerTy env cvs m=INR ty` THEN REWRITE_TAC[SOURCE_CLASS_FORMER_TY] THEN
  REPEAT(source_identity_match_case_tac THEN ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum"]) THEN
  REWRITE_TAC[injectivity "sum"] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[SOURCE_LEVELS_RANGE] THENL
   [ASM_MESON_TAC[toConstantVal];
    REWRITE_TAC[SOURCE_GET_DEFAULT] THEN COND_CASES_TAC THENL
     [ASM_MESON_TAC[ALL_EL];REWRITE_TAC[cv_type;SOURCE_FVARRANGE]]]);;
let SOURCE_CLASS_FORMER_TYPES_RANGE = prove
 (`!env cvs ms tys. source_envScoped env /\ ALL(\cv. source_fvarRange(cv_type cv)=0)cvs /\
   source_resultMapM(source_classFormerTy env cvs)ms=INR tys ==> ALL(\ty. source_fvarRange ty=0)tys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC(ISPECL[`ms:source_target_major list`;`source_classFormerTy env cvs`;`tys:kexpr list`;`\ty. source_fvarRange ty=0`]SOURCE_RESULT_MAPM_ALL) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CLASS_FORMER_TY_RANGE]);;
let SOURCE_TARGET_CTOR_AT_RANGE = prove
 (`!m cv. source_fvarRange(cv_type cv)=0 ==> source_fvarRange(source_targetCtorAt m cv)=0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_TARGET_CTOR_AT] THEN
  STRUCT_CASES_TAC(ISPEC `source_majorMember m`(cases "option")) THEN ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE]);;
let source_class_former_range_theorems=[
 "SOURCE_CLASS_FORMER_TY_RANGE",SOURCE_CLASS_FORMER_TY_RANGE;
 "SOURCE_CLASS_FORMER_TYPES_RANGE",SOURCE_CLASS_FORMER_TYPES_RANGE;
 "SOURCE_TARGET_CTOR_AT_RANGE",SOURCE_TARGET_CTOR_AT_RANGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CLASS FORMER RANGE VERIFIED] %s\n%!" name)source_class_former_range_theorems;;
