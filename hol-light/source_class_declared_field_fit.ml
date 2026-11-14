(* The generator's actual ctorDeclared is the specialization used by the
   raw-domain fitting theorem. Both own and outside target universes follow
   source_targetCtorAt; no replacement declaration is introduced. *)
open Con_leche;;
open Source_class_fields;;
open Source_projection_run;;
open Source_declared_field_fit;;
let SOURCE_CLASS_CTOR_DECLARED_RUN = prove
 (`!r env p tys rd ms c ca out.
   source_classCtorOf r env p tys rd ms c ca=INR out ==>
   source_instPisWith
    (source_majorArgs(source_getDefault ms c source_defaultMajor))
    (source_targetCtorAt(source_getDefault ms c source_defaultMajor)(FST ca))=
     SOME(source_ctorDeclared out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_CTOR_OF;LET_DEF;LET_END_DEF;
   SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[SOURCE_CTORDECLARED]);;
let SOURCE_CLASS_TARGET_CTOR_CLOSED = prove
 (`!m cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 ==>
   source_fvarRange(source_targetCtorAt m cv)=0 /\
   source_bvarBound(source_targetCtorAt m cv)=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_TARGET_CTOR_AT] THEN
  STRUCT_CASES_TAC(ISPEC `source_majorMember m`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND]);;
let SOURCE_CLASS_DECLARED_FIELD_FIT = prove
 (`!r env p tys rd ms c ca out ps raw fs body d fvs result S cval phi rho xs.
   source_classCtorOf r env p tys rd ms c ca=INR out /\
   source_fvarRange(cv_type(FST ca))=0 /\ source_bvarBound(cv_type(FST ca))=0 /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)
    (source_majorArgs(source_getDefault ms c source_defaultMajor)) /\
   source_stripPis(LENGTH(source_majorArgs(source_getDefault ms c source_defaultMajor)))
    (source_targetCtorAt(source_getDefault ms c source_defaultMajor)(FST ca))=SOME(ps,raw) /\
   source_stripPis(source_ctorNumFields out)raw=SOME(fs,body) /\
   source_openPisAtFvars(source_ctorNumFields out)(source_ctorDeclared out)d=SOME(fvs,result) ==>
   (source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))xs <=>
    source_spineFit S cval env phi
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)
      (source_majorArgs(source_getDefault ms c source_defaultMajor)))rho)fs xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_SPECIALIZED_DECLARED_FIELD_FIT THEN
  MAP_EVERY EXISTS_TAC[
   `source_targetCtorAt(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))`;
   `ps:kexpr list`;`raw:kexpr`;`body:kexpr`;`source_ctorDeclared out`;
   `source_ctorNumFields out`;`result:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;
   `rd:source_class_read`;`ms:source_target_major list`;`c:num`;`ca:constant_val#num`;
   `out:source_class_ctor`]SOURCE_CLASS_CTOR_DECLARED_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CLASS_TARGET_CTOR_CLOSED THEN ASM_REWRITE_TAC[]);;
let source_class_declared_field_fit_theorems=[
 "SOURCE_CLASS_CTOR_DECLARED_RUN",SOURCE_CLASS_CTOR_DECLARED_RUN;
 "SOURCE_CLASS_TARGET_CTOR_CLOSED",SOURCE_CLASS_TARGET_CTOR_CLOSED;
 "SOURCE_CLASS_DECLARED_FIELD_FIT",SOURCE_CLASS_DECLARED_FIELD_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS DECLARED FIELD FIT VERIFIED] %s\n%!" name)source_class_declared_field_fit_theorems;;
