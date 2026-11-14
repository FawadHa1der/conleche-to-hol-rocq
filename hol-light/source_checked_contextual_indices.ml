(* Accepted constructor return checks supply the raw and canonical telescope
   metadata for the actual generated result-index comparison. *)
open Con_leche;;
open Source_checked_canonical_indices;;
open Source_contextual_generated_indices;;
open Source_self_levels;;
let SOURCE_CHECKED_CONTEXTUAL_GENERATED_INDICES = prove
 (`!support name ni ctx r env fuel prog hi ds names holes cv nf cs st ks closed outs st'
     m extra xs S cval phi rho p tys rd ms c out d fvs ret sigma base.
   source_ctorReturnChecked support name(cv_lparams cv)(LENGTH ds)ni cv nf /\
   source_whnfFrames r env /\ LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\ LENGTH extra=LENGTH holes /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ source_boundVariables(APPEND ds holes) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi(MAP LParam(cv_lparams cv))ds names holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') /\
   source_findIndex name names=SOME m /\ LENGTH(xs:V list)=nf /\
   (!c i. source_findIndex c names=SOME i ==>
    spine_apps S(interp S cval env(EConst c(MAP LParam(cv_lparams cv)))phi(source_consValues extra rho))
     (list_of_seq(\j. source_consValues extra rho(hi-1-j))(LENGTH ds))=
       source_consValues extra rho(hi-1-(LENGTH ds+i))) /\
   source_classCtorOf r env p tys rd ms c(cv,nf)=INR out /\
   LENGTH(source_majorArgs(source_getDefault ms c source_defaultMajor))=LENGTH ds /\
   source_majorNumParams(source_getDefault ms c source_defaultMajor)=LENGTH ds /\
   source_targetCtorAt(source_getDefault ms c source_defaultMajor)cv=cv_type cv /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)(source_majorArgs(source_getDefault ms c source_defaultMajor)) /\
   source_openPisAtFvars nf(source_ctorDeclared out)d=SOME(fvs,ret) /\
   rho=source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi sigma)
     (source_majorArgs(source_getDefault ms c source_defaultMajor)))base ==>
   MAP(\a. interp S cval env a phi(source_consValues xs(source_consValues extra rho)))(source_readCtorResults hi nf closed)=
   MAP(\a. interp S cval env(source_readAt(d+nf)a)phi(source_consValues xs sigma))
    (source_drop(source_majorNumParams(source_getDefault ms c source_defaultMajor))(getAppArgs ret))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`support:kenv`;`name:kname`;`cv_lparams cv`;`LENGTH(ds:kexpr list)`;`ni:num`;`cv:constant_val`;`nf:num`]
   SOURCE_CHECKED_CANONICAL_INDEX_PARTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `fs:kexpr list`
   (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `canonical:kexpr`(X_CHOOSE_THEN `cfs:kexpr list`
    (X_CHOOSE_THEN `result:kexpr` STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;
   `r:source_calls`;
   `env:kenv`;
   `fuel:kexpr->num`;
   `prog:source_nest_hole list`;
   `hi:num`;
   `MAP LParam(cv_lparams cv)`;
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
   `MAP LParam(cv_lparams cv)`;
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
let source_checked_contextual_indices_theorems=[
 "SOURCE_CHECKED_CONTEXTUAL_GENERATED_INDICES",SOURCE_CHECKED_CONTEXTUAL_GENERATED_INDICES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED CONTEXTUAL INDICES VERIFIED] %s\n%!" name)source_checked_contextual_indices_theorems;;
