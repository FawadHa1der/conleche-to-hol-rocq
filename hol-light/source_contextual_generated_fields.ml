(* Join the actual positivity traversal and the actual generated constructor
   declaration. Normalized fields are retained unchanged; their fit is moved
   to the original generated opening using evaluated parameter values. *)
open Con_leche;;
open Source_contextual_ctor_raw_fit;;
open Source_generated_canonical_fields;;
let SOURCE_CONTEXTUAL_GENERATED_FIELD_FIT = prove
 (`!S cval phi ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st'
     rho extra canonical cfs crestResult xs p tys rd ms c out ps raw fs body d fvs result sigma base.
   SetTheory S /\ source_callsSound S cval env phi r /\
   LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\ LENGTH extra=LENGTH holes /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ source_boundVariables(APPEND ds holes) /\
   GSat S cval env(source_variableContext(APPEND ds holes))phi(source_consValues extra rho) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') /\
   source_instPisWith(source_nestPhs(LENGTH ds))(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME canonical /\
   source_stripPis nf canonical=SOME(cfs,crestResult) /\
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
   source_stripPis(LENGTH ds)(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME(ps,raw) /\
   source_stripPis nf raw=SOME(fs,body) /\
   source_openPisAtFvars nf(source_ctorDeclared out)d=SOME(fvs,result) /\
   rho=source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi sigma)
      (source_majorArgs(source_getDefault ms c source_defaultMajor)))base ==>
   (source_spineFit S cval env phi(source_consValues extra rho)(source_readCtorFields hi nf closed)xs <=>
    source_spineFit S cval env phi sigma(source_readFields d(MAP source_fvarTypeD fvs))xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`ctx:source_nest_ctx`;`r:source_calls`;
   `env:kenv`;`fuel:kexpr->num`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;
   `holes:kexpr list`;`cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;
   `closed:kexpr`;`outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`;`rho:num->V`;`extra:V list`;
   `canonical:kexpr`;`cfs:kexpr list`;`crestResult:kexpr`;`xs:V list`]SOURCE_CONTEXTUAL_CTOR_RAW_FIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
   `ms:source_target_major list`;`c:num`;`(cv:constant_val,nf:num)`;`out:source_class_ctor`]SOURCE_CLASS_CTOR_FIELDS) THEN
  ASM_REWRITE_TAC[FST;SND] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
   `ms:source_target_major list`;`c:num`;`(cv:constant_val,nf:num)`;`out:source_class_ctor`;`ps:kexpr list`;`raw:kexpr`;
   `fs:kexpr list`;`body:kexpr`;`canonical:kexpr`;`d:num`;`fvs:kexpr list`;`result:kexpr`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`phi:kname->num`;`sigma:num->V`;`base:num->V`;`xs:V list`]
   SOURCE_CLASS_CANONICAL_FIELD_FIT) THEN
  ASM_REWRITE_TAC[FST;SND] THEN ASM_MESON_TAC[]);;
let source_contextual_generated_fields_theorems=[
 "SOURCE_CONTEXTUAL_GENERATED_FIELD_FIT",SOURCE_CONTEXTUAL_GENERATED_FIELD_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTEXTUAL GENERATED FIELDS VERIFIED] %s\n%!" name)source_contextual_generated_fields_theorems;;
