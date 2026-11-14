(* Original signatures and selected positivity records supply the loose-index
   closure required by generation. The selected normal form is unchanged. *)
open Con_leche;;
open Source_class_fields;;
open Source_class_targets;;
open Source_generated_closure;;
open Source_projection_run;;
open Source_value_scope;;
open Source_table_scope;;
let SOURCE_CLASS_FORMER_TY_BVAR_CLOSED = prove
 (`!env cvs m ty. source_envScoped env /\
   ALL(\cv. source_bvarBound(cv_type cv)=0)cvs /\
   (!t. source_majorMember m=SOME t ==> t<LENGTH cvs) /\
   source_classFormerTy env cvs m=INR ty ==> source_bvarBound ty=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c ci. Env_find env c=SOME ci ==> source_bvarBound(cv_type(toConstantVal ci))=0` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SCOPE_DECLARATION;SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  UNDISCH_TAC `source_classFormerTy env cvs m=INR ty` THEN REWRITE_TAC[SOURCE_CLASS_FORMER_TY] THEN
  REPEAT(source_identity_match_case_tac THEN ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum"]) THEN
  REWRITE_TAC[injectivity "sum"] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[SOURCE_LEVELS_BOUND] THENL
   [ASM_MESON_TAC[toConstantVal];
    MP_TAC(ISPECL[`cvs:constant_val list`;`\cv. source_bvarBound(cv_type cv)=0`;`a:num`;
     `MK_constant_val NAnon [](EBVar 0)`]SOURCE_GET_DEFAULT_ALL) THEN BETA_TAC THEN ASM_MESON_TAC[]]);;
let SOURCE_TARGET_CTOR_AT_BVAR_CLOSED = prove
 (`!m cv. source_bvarBound(cv_type cv)=0 ==> source_bvarBound(source_targetCtorAt m cv)=0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_TARGET_CTOR_AT] THEN
  STRUCT_CASES_TAC(ISPEC `source_majorMember m`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_LEVELS_BOUND]);;
let SOURCE_NTH_OPTION_ALL = prove
 (`!xs:A list. !i x P. source_nthOption xs i=SOME x /\ ALL P xs ==> P x`,
  REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[ALL_EL]);;
let SOURCE_CLASS_CTOR_SIGNATURES_CLOSED = prove
 (`!r env p tys rd ms c ca out.
   source_bvarBound(cv_type(FST ca))=0 /\
   ALL(\e. source_bvarBound e=0)(source_majorArgs(source_getDefault ms c source_defaultMajor)) /\
   ALL(\e. source_bvarBound(source_nfType e)=0)(source_majorNfs(source_getDefault ms c source_defaultMajor)) /\
   source_classCtorOf r env p tys rd ms c ca=INR out ==>
   source_bvarBound(source_ctorDeclared out)=0 /\ source_bvarBound(source_ctorWalked out)=0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_CTOR_OF;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;injectivity "sum"] THEN
  STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[SOURCE_CTORDECLARED;SOURCE_CTORWALKED] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_INST_PIS_BVAR_CLOSED THEN MAP_EVERY EXISTS_TAC[
      `source_majorArgs(source_getDefault ms c source_defaultMajor)`;
      `source_targetCtorAt(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_TARGET_CTOR_AT_BVAR_CLOSED THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(BETA_RULE(ISPECL[
      `FILTER(\e. source_nfCtor e=cv_name(FST(ca:constant_val#num)))(source_majorNfs(source_getDefault ms c source_defaultMajor))`;
      `0`;`a:source_nest_ctor_nf`;`\e. source_bvarBound(source_nfType e)=0`]SOURCE_NTH_OPTION_ALL)) THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM;MEM_FILTER] THEN ASM_MESON_TAC[ALL_MEM]]);;
let source_class_signature_closure_theorems=[
 "SOURCE_CLASS_FORMER_TY_BVAR_CLOSED",SOURCE_CLASS_FORMER_TY_BVAR_CLOSED;
 "SOURCE_TARGET_CTOR_AT_BVAR_CLOSED",SOURCE_TARGET_CTOR_AT_BVAR_CLOSED;
 "SOURCE_NTH_OPTION_ALL",SOURCE_NTH_OPTION_ALL;
 "SOURCE_CLASS_CTOR_SIGNATURES_CLOSED",SOURCE_CLASS_CTOR_SIGNATURES_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CLASS SIGNATURE CLOSURE VERIFIED] %s\n%!" name)source_class_signature_closure_theorems;;
