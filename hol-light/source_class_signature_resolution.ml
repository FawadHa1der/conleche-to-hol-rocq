(* The exact first normalized record selected by constructor generation
   inherits historical support from the actual successful table filter.
   Historical support and checker execution environments remain distinct. *)
open Con_leche;;
open Source_class_signature_closure;;
open Source_class_fields;;
open Source_class_records;;
open Source_class_targets;;
open Source_target_major;;
open Source_nf_class_execution;;
open Source_resolution_syntax;;
open Source_resolution_crest;;
open Source_nf_resolved_record;;
open Source_lambda;;
open Source_block_telescope;;
open Source_projection_run;;
open Source_block_level_lists;;
let SOURCE_TARGET_CTOR_AT_RESOLVED = prove
 (`!m cv support. source_constsResolve support(cv_type cv) ==>
   source_constsResolve support(source_targetCtorAt m cv)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_TARGET_CTOR_AT] THEN
  STRUCT_CASES_TAC(ISPEC `source_majorMember m`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_RESOLVE_LEVELS]);;
let SOURCE_CLASS_CTOR_SIGNATURES_RESOLVED = prove
 (`!r env p tys rd ms c ca out support.
   source_constsResolve support(cv_type(FST ca)) /\
   ALL(source_constsResolve support)(source_majorArgs(source_getDefault ms c source_defaultMajor)) /\
   ALL(source_nfResolved support)(source_majorNfs(source_getDefault ms c source_defaultMajor)) /\
   source_classCtorOf r env p tys rd ms c ca=INR out ==>
   source_constsResolve support(source_ctorDeclared out) /\ source_constsResolve support(source_ctorWalked out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_CTOR_OF;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;injectivity "sum"] THEN
  STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[SOURCE_CTORDECLARED;SOURCE_CTORWALKED] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_INST_PIS_RESOLVES THEN MAP_EVERY EXISTS_TAC[
      `source_majorArgs(source_getDefault ms c source_defaultMajor)`;
      `source_targetCtorAt(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_TARGET_CTOR_AT_RESOLVED THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(BETA_RULE(ISPECL[
      `FILTER(\e. source_nfCtor e=cv_name(FST(ca:constant_val#num)))(source_majorNfs(source_getDefault ms c source_defaultMajor))`;
      `0`;`x:source_nest_ctor_nf`;`source_nfResolved support`]SOURCE_NTH_OPTION_ALL)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;MATCH_MP_TAC SOURCE_ALL_FILTER THEN FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[SOURCE_NF_RESOLVED]]]);;
let SOURCE_FILTERED_CTOR_SIGNATURES_RESOLVED = prove
 (`!r env p tys rd classes generated tbl c ca out support.
   source_constsResolve support(cv_type(FST ca)) /\
   ALL(source_constsResolve support)(source_majorArgs(source_getDefault generated c source_defaultMajor)) /\
   ALL(source_nfResolved support)tbl /\
   source_classesNfs r env p tys tbl classes=INR generated /\
   source_classCtorOf r env p tys rd generated c ca=INR out ==>
   source_constsResolve support(source_ctorDeclared out) /\ source_constsResolve support(source_ctorWalked out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\m. ALL(source_nfResolved support)(source_majorNfs m))generated` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASSES_NFS_NORMALS_ALL THEN
    MAP_EVERY EXISTS_TAC[`classes:source_target_major list`;`r:source_calls`;`env:kenv`;`p:source_block_shape`;
      `tys:kexpr list`;`tbl:source_nest_ctor_nf list`] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`generated:source_target_major list`;`source_nfResolved support`]SOURCE_DEFAULT_CLASS_NORMALS_ALL) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(MP_TAC o SPEC `c:num`)] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
    `generated:source_target_major list`;`c:num`;`ca:constant_val#num`;`out:source_class_ctor`;`support:kenv`]
    SOURCE_CLASS_CTOR_SIGNATURES_RESOLVED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_class_signature_resolution_theorems=[
 "SOURCE_TARGET_CTOR_AT_RESOLVED",SOURCE_TARGET_CTOR_AT_RESOLVED;
 "SOURCE_CLASS_CTOR_SIGNATURES_RESOLVED",SOURCE_CLASS_CTOR_SIGNATURES_RESOLVED;
 "SOURCE_FILTERED_CTOR_SIGNATURES_RESOLVED",SOURCE_FILTERED_CTOR_SIGNATURES_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS SIGNATURE RESOLUTION VERIFIED] %s\n%!" name)source_class_signature_resolution_theorems;;
