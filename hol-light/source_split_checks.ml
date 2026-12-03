(* CheckerSplit.lean's pure seam: syntactic installation guards and the
   ordered inference half. Memo-state refinement is separate from this
   source_calls interface; phase B never reruns the declaration installer. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_quick;;
open Source_declaration_checks;;
let source_split_kind_INDUCT,source_split_kind_RECURSION = define_type
 "source_split_kind = SourceSplitDefn | SourceSplitThm | SourceSplitOpaque";;
let source_split_group_INDUCT,source_split_group_RECURSION = define_type
 "source_split_group = SourceSplitGroup source_split_kind constant_val kexpr";;
let SOURCE_SPLIT_GROUP_KIND = new_recursive_definition source_split_group_RECURSION
 `!k cv v. source_splitGroupKind(SourceSplitGroup k cv v)=k`;;
let SOURCE_SPLIT_GROUP_CV = new_recursive_definition source_split_group_RECURSION
 `!k cv v. source_splitGroupCv(SourceSplitGroup k cv v)=cv`;;
let SOURCE_SPLIT_GROUP_VALUE = new_recursive_definition source_split_group_RECURSION
 `!k cv v. source_splitGroupValue(SourceSplitGroup k cv v)=v`;;
let SOURCE_SPLIT_INSTALL_HEADER = new_definition
 `source_splitInstallHeader env cv=
   source_bind(source_guard(Env_find env(cv_name cv)=NONE)SourceInvalid SourceDuplicateName)(\unused.
   source_bind(source_guard(~MEM(cv_name cv)source_reservedBasisNames)SourceInvalid SourceReservedName)(\unused.
   source_bind(source_guard(source_nameNodup(cv_lparams cv))SourceInvalid SourceDuplicateLevels)(\unused.
   source_bind(source_guard(source_bvarBound(cv_type cv)=0)SourceInvalid SourceLooseVariable)(\unused.
   source_bind(source_guard(~source_hasFvar(cv_type cv))SourceInvalid SourceFreeVariable)(\unused.
   source_bind(source_guard(source_exprParams(cv_lparams cv)(cv_type cv))SourceInvalid SourceUndeclaredLevel)(\unused.
   source_guard(source_constsResolve env(cv_type cv))(source_unresolvedKind env(cv_type cv))SourceUnresolvedConstant))))))`;;
let SOURCE_SPLIT_INSTALL_VALUE = new_definition
 `source_splitInstallValue env cv value=
   source_bind(source_guard(source_bvarBound value=0)SourceInvalid SourceLooseVariable)(\unused.
   source_bind(source_guard(~source_hasFvar value)SourceInvalid SourceFreeVariable)(\unused.
   source_bind(source_guard(source_exprParams(cv_lparams cv)value)SourceInvalid SourceUndeclaredLevel)(\unused.
   source_guard(source_constsResolve env value)(source_unresolvedKind env value)SourceUnresolvedConstant)))`;;
let SOURCE_SPLIT_INSTALL_GUARDS = new_definition
 `source_splitInstallGuards env cv value=source_bind(source_splitInstallHeader env cv)
   (\unused. source_splitInstallValue env cv value)`;;
let SOURCE_SPLIT_CHECK_GROUP = new_definition
 `source_splitCheckGroup r env group=
   let cv=source_splitGroupCv group in let value=source_splitGroupValue group in
   source_bind(source_call_infer r env 0(cv_type cv))(\st.
   source_bind(source_ensureSort r env 0 st)(\u.
   source_bind(if source_splitGroupKind group=SourceSplitThm then
     source_bind(source_liftFueled SourceUniverseMismatch(uc_equiv u LZero))(\ok.
     source_bind(source_guard ok SourceInvalid SourceUniverseMismatch)(\unused.
       source_splitInstallValue env cv value)) else INR T)(\unused.
   source_bind(source_call_infer r env 0 value)(\ty.
   source_bind(source_call_defeq r env 0 ty(cv_type cv))(\ok.
     source_guard ok SourceInvalid SourceCoreReductionUnsupported)))))`;;
let SOURCE_SPLIT_HEADER_RUN = prove
 (`!env cv x. source_splitInstallHeader env cv=INR x <=> x=T /\
   Env_find env(cv_name cv)=NONE /\ ~MEM(cv_name cv)source_reservedBasisNames /\
   source_nameNodup(cv_lparams cv) /\ source_bvarBound(cv_type cv)=0 /\
   ~source_hasFvar(cv_type cv) /\ source_exprParams(cv_lparams cv)(cv_type cv) /\
   source_constsResolve env(cv_type cv)`,
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_HEADER;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN] THEN MESON_TAC[]);;
let SOURCE_SPLIT_VALUE_RUN = prove
 (`!env cv value x. source_splitInstallValue env cv value=INR x <=> x=T /\
   source_bvarBound value=0 /\ ~source_hasFvar value /\
   source_exprParams(cv_lparams cv)value /\ source_constsResolve env value`,
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_VALUE;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN] THEN MESON_TAC[]);;
let SOURCE_SPLIT_GROUP_RUN = prove
 (`!r env kind cv value x.
   source_splitCheckGroup r env(SourceSplitGroup kind cv value)=INR x <=>
   x=T /\ ?st u ty.
     source_call_infer r env 0(cv_type cv)=INR st /\ source_ensureSort r env 0 st=INR u /\
     (kind=SourceSplitThm ==> uc_equiv u LZero=SOME T /\ source_splitInstallValue env cv value=INR T) /\
     source_call_infer r env 0 value=INR ty /\ source_call_defeq r env 0 ty(cv_type cv)=INR T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_CHECK_GROUP;SOURCE_SPLIT_GROUP_CV;
    SOURCE_SPLIT_GROUP_VALUE;SOURCE_SPLIT_GROUP_KIND;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN
  ASM_CASES_TAC `kind=SourceSplitThm` THEN ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;
    SOURCE_LIFT_FUELED_TRUE;injectivity "sum"] THEN
  MESON_TAC[SOURCE_SPLIT_VALUE_RUN]);;
let SOURCE_SPLIT_CHECKED_CALLS = prove
 (`!r env kind cv value.
   source_splitInstallHeader env cv=INR T /\
   (kind=SourceSplitThm \/ source_splitInstallValue env cv value=INR T) /\
   source_splitCheckGroup r env(SourceSplitGroup kind cv value)=INR T ==>
   source_checkConstantVal r env cv=INR T /\ source_checkValue r env cv value=INR T /\
   (kind=SourceSplitThm ==> ?st u. source_call_infer r env 0(cv_type cv)=INR st /\
     source_ensureSort r env 0 st=INR u /\ uc_equiv u LZero=SOME T)`,
  REWRITE_TAC[SOURCE_SPLIT_HEADER_RUN;SOURCE_SPLIT_VALUE_RUN;SOURCE_SPLIT_GROUP_RUN;
    SOURCE_CHECK_CONSTANT_RUN;SOURCE_CHECK_VALUE_RUN] THEN MESON_TAC[]);;
let SOURCE_SPLIT_GROUP_UNIT = prove
 (`!r env group x. source_splitCheckGroup r env group=INR x ==> x=T`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `group:source_split_group`(cases "source_split_group")) THEN
  REWRITE_TAC[SOURCE_SPLIT_GROUP_RUN] THEN MESON_TAC[]);;
let source_split_checks_theorems=[
 "SOURCE_SPLIT_HEADER_RUN",SOURCE_SPLIT_HEADER_RUN;
 "SOURCE_SPLIT_VALUE_RUN",SOURCE_SPLIT_VALUE_RUN;
 "SOURCE_SPLIT_GROUP_RUN",SOURCE_SPLIT_GROUP_RUN;
 "SOURCE_SPLIT_CHECKED_CALLS",SOURCE_SPLIT_CHECKED_CALLS;
 "SOURCE_SPLIT_GROUP_UNIT",SOURCE_SPLIT_GROUP_UNIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SPLIT CHECKS VERIFIED] %s\n%!" name)source_split_checks_theorems;;
