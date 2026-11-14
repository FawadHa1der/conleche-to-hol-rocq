(* Original return guards and the actual traversal construct the metadata
   for index comparison at arbitrary checked universe instances. *)
open Con_leche;;
open Source_universe_ctor_metadata;;
open Source_contextual_generated_indices;;
open Source_self_levels;;
let SOURCE_INSTANCE_CONTEXTUAL_GENERATED_INDICES = prove
 (`!support name ni ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st'
     m extra xs S cval phi rho p tys rd ms c out d fvs ret sigma base.
   LENGTH us=LENGTH(cv_lparams cv) /\
   source_ctorReturnChecked support name(cv_lparams cv)(LENGTH ds)ni cv nf /\
   source_whnfFrames r env /\ LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\ LENGTH extra=LENGTH holes /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ source_boundVariables(APPEND ds holes) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') /\
   source_findIndex name names=SOME m /\ LENGTH(xs:V list)=nf /\
   (!c i. source_findIndex c names=SOME i ==>
    spine_apps S(interp S cval env(EConst c us)phi(source_consValues extra rho))
     (list_of_seq(\j. source_consValues extra rho(hi-1-j))(LENGTH ds))=
       source_consValues extra rho(hi-1-(LENGTH ds+i))) /\
   source_classCtorOf r env p tys rd ms c(cv,nf)=INR out /\
   LENGTH(source_majorArgs(source_getDefault ms c source_defaultMajor))=LENGTH ds /\
   source_majorNumParams(source_getDefault ms c source_defaultMajor)=LENGTH ds /\
   source_targetCtorAt(source_getDefault ms c source_defaultMajor)cv=source_instantiateLevels(cv_lparams cv)us(cv_type cv) /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)(source_majorArgs(source_getDefault ms c source_defaultMajor)) /\
   source_openPisAtFvars nf(source_ctorDeclared out)d=SOME(fvs,ret) /\
   rho=source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi sigma)
     (source_majorArgs(source_getDefault ms c source_defaultMajor)))base ==>
   MAP(\a. interp S cval env a phi(source_consValues xs(source_consValues extra rho)))(source_readCtorResults hi nf closed)=
   MAP(\a. interp S cval env(source_readAt(d+nf)a)phi(source_consValues xs sigma))
    (source_drop(source_majorNumParams(source_getDefault ms c source_defaultMajor))(getAppArgs ret))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nameNodup(cv_lparams cv)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_CTORS_HEAD_TYPED];ALL_TAC] THEN
  MP_TAC(SPECL[`support:kenv`;`name:kname`;`LENGTH(ds:kexpr list)`;`ni:num`;`cv:constant_val`;`nf:num`;`us:klevel list`]
   SOURCE_INSTANTIATED_CTOR_INDEX_PARTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `fs:kexpr list`
   (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `canonical:kexpr`(X_CHOOSE_THEN `cfs:kexpr list`
    (X_CHOOSE_THEN `result:kexpr` STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;
   `r:source_calls`;
   `env:kenv`;
   `fuel:kexpr->num`;
   `prog:source_nest_hole list`;
   `hi:num`;
   `us:klevel list`;
   `ds:kexpr list`;
   `names:kname list`;
   `holes:kexpr list`;
   `cv:constant_val`;
   `nf:num`;
   `cs:(constant_val#num)list`;
   `st:source_nest_state`;
   `ks:source_nest_kind list`;
   `closed:kexpr`;
   `outs:(source_nest_kind list#kexpr)list`;
   `st':source_nest_state`;
   `canonical:kexpr`;
   `cfs:kexpr list`;
   `result:kexpr`;
   `ps:kexpr list`;
   `raw:kexpr`;
   `fs:kexpr list`;
   `body:kexpr`;
   `name:kname`;
   `us:klevel list`;
   `m:num`;
   `extra:V list`;
   `xs:V list`;
   `S:st_ops`;
   `cval:kname->(kname->num)->V`;
   `phi:kname->num`;
   `rho:num->V`;
   `p:source_block_shape`;
   `tys:kexpr list`;
   `rd:source_class_read`;
   `ms:source_target_major list`;
   `c:num`;
   `out:source_class_ctor`;
   `d:num`;
   `fvs:kexpr list`;
   `ret:kexpr`;
   `sigma:num->V`;
   `base:num->V`]SOURCE_CONTEXTUAL_GENERATED_INDEX_VALUES) THEN
  ASM_REWRITE_TAC[SOURCE_INSTANTIATE_SELF]);;
let source_instance_contextual_indices_theorems=[
 "SOURCE_INSTANCE_CONTEXTUAL_GENERATED_INDICES",SOURCE_INSTANCE_CONTEXTUAL_GENERATED_INDICES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INSTANCE CONTEXTUAL INDICES VERIFIED] %s\n%!" name)source_instance_contextual_indices_theorems;;
