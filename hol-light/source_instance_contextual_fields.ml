(* Arbitrary checked universe instances retain the original field-fit
   transfer, with duplicate levels rejected by the actual traversal. *)
open Con_leche;;
open Source_universe_ctor_metadata;;
open Source_contextual_generated_fields;;
open Source_self_levels;;
let SOURCE_INSTANCE_CONTEXTUAL_GENERATED_FIELDS = prove
 (`!support name ni S cval phi ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st'
     rho extra xs p tys rd ms c out d fvs result sigma base.
   LENGTH us=LENGTH(cv_lparams cv) /\
   source_ctorReturnChecked support name(cv_lparams cv)(LENGTH ds)ni cv nf /\
   SetTheory S /\ source_callsSound S cval env phi r /\
   LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\ LENGTH extra=LENGTH holes /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ source_boundVariables(APPEND ds holes) /\
   GSat S cval env(source_variableContext(APPEND ds holes))phi(source_consValues extra rho) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') /\
   (!name m. source_findIndex name names=SOME m ==>
    spine_apps S(interp S cval env(EConst name us)phi(source_consValues extra rho))
     (list_of_seq(\i. source_consValues extra rho(hi-1-i))(LENGTH ds))=
      source_consValues extra rho(hi-1-(LENGTH ds+m))) /\
   source_classCtorOf r env p tys rd ms c(cv,nf)=INR out /\
   LENGTH(source_majorArgs(source_getDefault ms c source_defaultMajor))=LENGTH ds /\
   source_targetCtorAt(source_getDefault ms c source_defaultMajor)cv=
    source_instantiateLevels(cv_lparams cv)us(cv_type cv) /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)
    (source_majorArgs(source_getDefault ms c source_defaultMajor)) /\
   source_openPisAtFvars nf(source_ctorDeclared out)d=SOME(fvs,result) /\
   rho=source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi sigma)
      (source_majorArgs(source_getDefault ms c source_defaultMajor)))base ==>
   (source_spineFit S cval env phi(source_consValues extra rho)(source_readCtorFields hi nf closed)xs <=>
    source_spineFit S cval env phi sigma(source_readFields d(MAP source_fvarTypeD fvs))xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nameNodup(cv_lparams cv)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_CTORS_HEAD_TYPED];ALL_TAC] THEN
  MP_TAC(SPECL[`support:kenv`;`name:kname`;`LENGTH(ds:kexpr list)`;`ni:num`;`cv:constant_val`;`nf:num`;`us:klevel list`]
   SOURCE_INSTANTIATED_CTOR_INDEX_PARTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `fs:kexpr list`
   (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `canonical:kexpr`(X_CHOOSE_THEN `cfs:kexpr list`
    (X_CHOOSE_THEN `crestResult:kexpr` STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:kexpr->num`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;`outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`;`rho:num->V`;`extra:V list`;`canonical:kexpr`;`cfs:kexpr list`;`crestResult:kexpr`;`xs:V list`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;`ms:source_target_major list`;`c:num`;`out:source_class_ctor`;`ps:kexpr list`;`raw:kexpr`;`fs:kexpr list`;`body:kexpr`;`d:num`;`fvs:kexpr list`;`result:kexpr`;`sigma:num->V`;`base:num->V`]SOURCE_CONTEXTUAL_GENERATED_FIELD_FIT) THEN
  ASM_REWRITE_TAC[SOURCE_INSTANTIATE_SELF]);;
let source_instance_contextual_fields_theorems=[
 "SOURCE_INSTANCE_CONTEXTUAL_GENERATED_FIELDS",SOURCE_INSTANCE_CONTEXTUAL_GENERATED_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INSTANCE CONTEXTUAL FIELDS VERIFIED] %s\n%!" name)source_instance_contextual_fields_theorems;;
