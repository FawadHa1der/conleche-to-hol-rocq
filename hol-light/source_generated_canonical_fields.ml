(* The original generated ctorDeclared field telescope and the retained
   canonical parameter specialization fit the same values. The canonical
   parameter frame is built from the actual generated argument readings. *)
open Con_leche;;
open Source_class_declared_field_fit;;
open Source_canonical_raw_fields;;
let SOURCE_DECLARED_CANONICAL_FIELD_FIT = prove
 (`!args cty ps raw fs body declared canonical nf d S cval env phi rho base fvs result xs.
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   source_stripPis(LENGTH args)cty=SOME(ps,raw) /\ source_stripPis nf raw=SOME(fs,body) /\
   source_instPisWith args cty=SOME declared /\
   source_instPisWith(source_nestPhs(LENGTH args))cty=SOME canonical /\
   source_openPisAtFvars nf declared d=SOME(fvs,result) ==>
   (source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))xs <=>
    source_spineFit S cval env phi
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)base)
     (source_readCtorFields(LENGTH args)nf canonical)xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange declared<=d /\ source_bvarBound declared=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INST_PIS_SCOPED THEN MAP_EVERY EXISTS_TAC[`args:kexpr list`;`cty:kexpr`] THEN
    ASM_REWRITE_TAC[LE_0];ALL_TAC] THEN
  MP_TAC(SPECL[`nf:num`;`declared:kexpr`;`d:num`;`fvs:kexpr list`;`result:kexpr`]
   SOURCE_OPENED_CTOR_FIELDS_BOUNDS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`args:kexpr list`;`cty:kexpr`;`ps:kexpr list`;`raw:kexpr`;`fs:kexpr list`;`body:kexpr`;
   `declared:kexpr`;`nf:num`;`d:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `rho:num->V`;`base:num->V`;`xs:V list`]SOURCE_SPECIALIZED_RAW_FIELDS_BASE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`LENGTH(args:kexpr list)`;`cty:kexpr`;`ps:kexpr list`;`raw:kexpr`;`nf:num`;`fs:kexpr list`;
   `body:kexpr`;`canonical:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)(args:kexpr list))base`;
   `xs:V list`]SOURCE_CANONICAL_RAW_FIELDS_FIT) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_CLASS_CANONICAL_FIELD_FIT = prove
 (`!r env p tys rd ms c ca out ps raw fs body canonical d fvs result S cval phi rho base xs.
   source_classCtorOf r env p tys rd ms c ca=INR out /\
   source_fvarRange(cv_type(FST ca))=0 /\ source_bvarBound(cv_type(FST ca))=0 /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)
    (source_majorArgs(source_getDefault ms c source_defaultMajor)) /\
   source_stripPis(LENGTH(source_majorArgs(source_getDefault ms c source_defaultMajor)))
    (source_targetCtorAt(source_getDefault ms c source_defaultMajor)(FST ca))=SOME(ps,raw) /\
   source_stripPis(source_ctorNumFields out)raw=SOME(fs,body) /\
   source_instPisWith(source_nestPhs(LENGTH(source_majorArgs(source_getDefault ms c source_defaultMajor))))
    (source_targetCtorAt(source_getDefault ms c source_defaultMajor)(FST ca))=SOME canonical /\
   source_openPisAtFvars(source_ctorNumFields out)(source_ctorDeclared out)d=SOME(fvs,result) ==>
   (source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))xs <=>
    source_spineFit S cval env phi
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)
       (source_majorArgs(source_getDefault ms c source_defaultMajor)))base)
     (source_readCtorFields(LENGTH(source_majorArgs(source_getDefault ms c source_defaultMajor)))
       (source_ctorNumFields out)canonical)xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_DECLARED_CANONICAL_FIELD_FIT THEN
  MAP_EVERY EXISTS_TAC[
   `source_targetCtorAt(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))`;
   `ps:kexpr list`;`raw:kexpr`;`fs:kexpr list`;`body:kexpr`;`source_ctorDeclared out`;`result:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;
   `rd:source_class_read`;`ms:source_target_major list`;`c:num`;`ca:constant_val#num`;
   `out:source_class_ctor`]SOURCE_CLASS_CTOR_DECLARED_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CLASS_TARGET_CTOR_CLOSED THEN ASM_REWRITE_TAC[]);;
let source_generated_canonical_fields_theorems=[
 "SOURCE_DECLARED_CANONICAL_FIELD_FIT",SOURCE_DECLARED_CANONICAL_FIELD_FIT;
 "SOURCE_CLASS_CANONICAL_FIELD_FIT",SOURCE_CLASS_CANONICAL_FIELD_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED CANONICAL FIELDS VERIFIED] %s\n%!" name)source_generated_canonical_fields_theorems;;
