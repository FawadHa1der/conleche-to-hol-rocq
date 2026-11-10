(* Generated recursor constants are checked, then compared with stream types. *)
open Con_leche;;
open Source_syntax;;
open Source_inference;;
open Source_quick;;
open Source_declaration_checks;;
open Source_declaration_semantics;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_nest_syntax;;
open Source_nest_context;;
open Source_class_read;;
open Source_class_records;;
open Source_class_generate;;
let SOURCE_CLASS_CONST_OK = new_definition
 `source_classConstOk r env cv=
   source_bind(source_guard(Env_find env(cv_name cv)=NONE)SourceInvalid SourceDuplicateName)(\unused.
   source_bind(source_guard(~MEM(cv_name cv)source_reservedBasisNames)SourceInvalid SourceReservedName)(\unused.
   source_bind(source_guard(source_nameNodup(cv_lparams cv))SourceInvalid SourceDuplicateLevels)(\unused.
   source_bind(source_guard(source_bvarBound(cv_type cv)=0)SourceInternal SourceLooseVariable)(\unused.
   source_bind(source_guard(~source_hasFvar(cv_type cv))SourceInternal SourceFreeVariable)(\unused.
   source_bind(source_guard(source_exprParams(cv_lparams cv)(cv_type cv))SourceInvalid SourceUndeclaredLevel)(\unused.
   source_bind(source_guard(source_constsResolve env(cv_type cv))
     (if source_mentionsConst source_sorryAxName(cv_type cv) then SourceUnsupported else SourceInvalid)SourceUnresolvedConstant)(\unused.
   source_bind(source_call_infer r env 0(cv_type cv))(\ty.
   source_bind(source_ensureSort r env 0 ty)(\u. INR T)))))))))`;;
let SOURCE_CLASS_REC_TY_OK = new_definition
 `source_classRecTyOk r env g k rc cvi c=let ci=source_getDefault(source_genClasses g)c source_defaultMajor in
   source_bind(source_guard(source_rs_tgt rc=(match source_majorMember ci with SOME t -> t | NONE -> k))SourceInvalid SourceNonValidOccurrence)(\unused.
   source_bind(source_guard(source_rs_rP rc=source_genNumParams g+LENGTH(source_genSlots g) /\
     source_rs_mI rc=source_rs_rP rc+source_majorNumIndices ci)SourceInvalid SourceParameterMismatch)(\unused.
   source_bind(source_unwrap SourceInternal SourceFormerTelescope(source_classGenRecTy g c))(\ty.
   let cvg=MK_constant_val(cv_name(source_rs_cvR rc))(cv_lparams(source_rs_cvR rc))ty in
   source_bind(source_classConstOk r env cvg)(\unused.
   source_bind(source_call_defeq r env 0(cv_type cvi)(cv_type cvg))(\ok.
   source_bind(source_guard ok SourceInvalid SourceFormerSort)(\unused. INR cvg))))))`;;
let SOURCE_CLASS_REC_TYS_OK = new_recursive_definition list_RECURSION
 `(!r env g k cvs cs. source_classRecTysOk r env g k [] cvs cs=INR []) /\
  (!rc rcs r env g k cvs cs. source_classRecTysOk r env g k(CONS rc rcs)cvs cs=
   match cvs,cs with CONS cv rest,CONS c more ->
    source_bind(source_classRecTyOk r env g k rc cv c)(\x.
    source_bind(source_classRecTysOk r env g k rcs rest more)(\xs. INR(CONS x xs)))
   | _ -> source_fail SourceInternal SourceFormerTelescope)`;;
let SOURCE_CLASS_STREAM_RECS = new_recursive_definition list_RECURSION
 `(!r env. source_classStreamRecs r env []=INR []) /\
  (!rc rcs r env. source_classStreamRecs r env(CONS rc rcs)=
   source_bind(source_checkConstantVal r env(source_rs_cvR rc))(\unused.
   source_bind(source_classStreamRecs r env rcs)(\cvs. INR(CONS(source_rs_cvR rc)cvs))))`;;
let SOURCE_CLASS_CONST_RUN = prove
 (`!r env cv. source_classConstOk r env cv=INR T <=>
   Env_find env(cv_name cv)=NONE /\ ~MEM(cv_name cv)source_reservedBasisNames /\ source_nameNodup(cv_lparams cv) /\
   source_bvarBound(cv_type cv)=0 /\ ~source_hasFvar(cv_type cv) /\ source_exprParams(cv_lparams cv)(cv_type cv) /\
   source_constsResolve env(cv_type cv) /\ ?ty u. source_call_infer r env 0(cv_type cv)=INR ty /\ source_ensureSort r env 0 ty=INR u`,
  REWRITE_TAC[SOURCE_CLASS_CONST_OK;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_CLASS_CONST_UNIT = prove
 (`!r env cv out. source_classConstOk r env cv=INR out ==> out=T`,
  REWRITE_TAC[SOURCE_CLASS_CONST_OK;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_CLASS_CONST_ACCEPTANCE = prove
 (`!r env cv. source_classConstOk r env cv=INR T <=> source_checkConstantVal r env cv=INR T`,
  REWRITE_TAC[SOURCE_CLASS_CONST_RUN;SOURCE_CHECK_CONSTANT_RUN]);;
let SOURCE_CLASS_CONST_TYPE = prove
 (`!S cval env phi r cv rho. SetTheory S /\ source_callsSound S cval env phi r /\ source_classConstOk r env cv=INR T ==>
   source_gradedTy S cval env phi rho(cv_type cv)`,
  REWRITE_TAC[SOURCE_CLASS_CONST_ACCEPTANCE] THEN MESON_TAC[SOURCE_DECLARATION_TYPE]);;
let SOURCE_CLASS_REC_TY_GENERATED = prove
 (`!r env g k rc cvi c cvg. source_classRecTyOk r env g k rc cvi c=INR cvg ==>
   source_classGenRecTy g c=SOME(cv_type cvg) /\ cv_name cvg=cv_name(source_rs_cvR rc) /\
   cv_lparams cvg=cv_lparams(source_rs_cvR rc) /\ source_classConstOk r env cvg=INR T /\
   source_call_defeq r env 0(cv_type cvi)(cv_type cvg)=INR T`,
  REWRITE_TAC[SOURCE_CLASS_REC_TY_OK;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[cv_type;cv_name;cv_lparams] THEN
  ASM_MESON_TAC[SOURCE_CLASS_CONST_UNIT]);;
let SOURCE_CLASS_REC_TYS_LENGTH = prove
 (`!rcs r env g k cvs cs gens. source_classRecTysOk r env g k rcs cvs cs=INR gens ==> LENGTH gens=LENGTH rcs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_REC_TYS_OK;injectivity "sum"] THEN MESON_TAC[LENGTH];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_REC_TYS_OK] THEN
    STRUCT_CASES_TAC(ISPEC `cvs:constant_val list`(cases "list")) THEN STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum"] THEN ASM_MESON_TAC[LENGTH]]);;
let SOURCE_CLASS_STREAM_RECS_VALUES = prove
 (`!rcs r env cvs. source_classStreamRecs r env rcs=INR cvs ==> cvs=MAP source_rs_cvR rcs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_STREAM_RECS;SOURCE_BIND_SUCCESS;injectivity "sum";MAP] THEN ASM_MESON_TAC[]);;
let source_rec_typecheck_theorems = [
 "SOURCE_CLASS_CONST_RUN",SOURCE_CLASS_CONST_RUN;
 "SOURCE_CLASS_CONST_UNIT",SOURCE_CLASS_CONST_UNIT;
 "SOURCE_CLASS_CONST_ACCEPTANCE",SOURCE_CLASS_CONST_ACCEPTANCE;
 "SOURCE_CLASS_CONST_TYPE",SOURCE_CLASS_CONST_TYPE;
 "SOURCE_CLASS_REC_TY_GENERATED",SOURCE_CLASS_REC_TY_GENERATED;
 "SOURCE_CLASS_REC_TYS_LENGTH",SOURCE_CLASS_REC_TYS_LENGTH;
 "SOURCE_CLASS_STREAM_RECS_VALUES",SOURCE_CLASS_STREAM_RECS_VALUES];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE REC TYPECHECK VERIFIED] %s\n%!" name)source_rec_typecheck_theorems;;
