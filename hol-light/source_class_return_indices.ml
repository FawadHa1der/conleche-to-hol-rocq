(* The actual class constructor uses its own ctorDeclared and target
   universe instance. Its reopened indices read the original raw result. *)
open Con_leche;;
open Source_class_declared_field_fit;;
open Source_declared_index_values;;
let SOURCE_CLASS_DECLARED_RETURN_INDICES = prove
 (`!r env p tys rd ms c ca out ps raw fs body d fvs result name us S cval phi rho base xs.
   source_classCtorOf r env p tys rd ms c ca=INR out /\
   source_fvarRange(cv_type(FST ca))=0 /\ source_bvarBound(cv_type(FST ca))=0 /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)
    (source_majorArgs(source_getDefault ms c source_defaultMajor)) /\
   source_stripPis(LENGTH(source_majorArgs(source_getDefault ms c source_defaultMajor)))
    (source_targetCtorAt(source_getDefault ms c source_defaultMajor)(FST ca))=SOME(ps,raw) /\
   source_stripPis(source_ctorNumFields out)raw=SOME(fs,body) /\
   source_openPisAtFvars(source_ctorNumFields out)(source_ctorDeclared out)d=SOME(fvs,result) /\
   getAppFn body=EConst name us /\ LENGTH(xs:V list)=source_ctorNumFields out ==>
   MAP(\a. interp S cval env(source_readAt(d+source_ctorNumFields out)a)phi(source_consValues xs rho))
     (source_drop(source_majorNumParams(source_getDefault ms c source_defaultMajor))(getAppArgs result))=
   MAP(\a. interp S cval env a phi(source_consValues xs(source_consValues
      (MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_majorArgs(source_getDefault ms c source_defaultMajor)))base)))
     (source_drop(source_majorNumParams(source_getDefault ms c source_defaultMajor))(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
   `ms:source_target_major list`;`c:num`;`ca:constant_val#num`;`out:source_class_ctor`]SOURCE_CLASS_CTOR_DECLARED_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`source_getDefault ms c source_defaultMajor`;`FST(ca:constant_val#num)`]SOURCE_CLASS_TARGET_CTOR_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_majorArgs(source_getDefault ms c source_defaultMajor)`;
   `source_targetCtorAt(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))`;`ps:kexpr list`;`raw:kexpr`;
   `source_ctorNumFields out`;`fs:kexpr list`;`body:kexpr`;`source_ctorDeclared out`;`fvs:kexpr list`;`result:kexpr`;
   `source_majorNumParams(source_getDefault ms c source_defaultMajor)`;`name:kname`;`us:klevel list`;`d:num`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`base:num->V`;`xs:V list`]
    SOURCE_DECLARED_RETURN_INDEX_VALUES) THEN ASM_REWRITE_TAC[]);;
let source_class_return_indices_theorems=[
 "SOURCE_CLASS_DECLARED_RETURN_INDICES",SOURCE_CLASS_DECLARED_RETURN_INDICES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS RETURN INDICES VERIFIED] %s\n%!" name)source_class_return_indices_theorems;;
