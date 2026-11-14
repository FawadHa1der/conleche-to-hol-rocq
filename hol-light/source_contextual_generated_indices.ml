(* The actual normalized result table and actual generated ctorDeclared
   opening have equal index-value lists at their respective exact frames. *)
open Con_leche;;
open Source_contextual_raw_indices;;
open Source_class_return_indices;;
let SOURCE_CONTEXTUAL_GENERATED_INDEX_VALUES = prove
 (`!ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st'
     canonical cfs result ps raw fs body name rawUs m extra xs S cval phi rho p tys rd ms c out d fvs ret sigma base.
   source_whnfFrames r env /\ LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\ LENGTH extra=LENGTH holes /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ source_boundVariables(APPEND ds holes) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') /\
   source_instPisWith(source_nestPhs(LENGTH ds))(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME canonical /\
   source_stripPis nf canonical=SOME(cfs,result) /\ source_returnPrefix(LENGTH ds)result=SOME(name,us) /\
   source_findIndex name names=SOME m /\
   source_stripPis(LENGTH ds)(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME(ps,raw) /\
   source_stripPis nf raw=SOME(fs,body) /\ getAppFn body=EConst name rawUs /\ LENGTH(xs:V list)=nf /\
   (!c i. source_findIndex c names=SOME i ==>
    spine_apps S(interp S cval env(EConst c us)phi(source_consValues extra rho))
     (list_of_seq(\j. source_consValues extra rho(hi-1-j))(LENGTH ds))=
       source_consValues extra rho(hi-1-(LENGTH ds+i))) /\
   source_classCtorOf r env p tys rd ms c(cv,nf)=INR out /\
   LENGTH(source_majorArgs(source_getDefault ms c source_defaultMajor))=LENGTH ds /\
   source_majorNumParams(source_getDefault ms c source_defaultMajor)=LENGTH ds /\
   source_targetCtorAt(source_getDefault ms c source_defaultMajor)cv=
     source_instantiateLevels(cv_lparams cv)us(cv_type cv) /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)(source_majorArgs(source_getDefault ms c source_defaultMajor)) /\
   source_openPisAtFvars nf(source_ctorDeclared out)d=SOME(fvs,ret) /\
   rho=source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi sigma)
     (source_majorArgs(source_getDefault ms c source_defaultMajor)))base ==>
   MAP(\a. interp S cval env a phi(source_consValues xs(source_consValues extra rho)))(source_readCtorResults hi nf closed)=
   MAP(\a. interp S cval env(source_readAt(d+nf)a)phi(source_consValues xs sigma))
    (source_drop(source_majorNumParams(source_getDefault ms c source_defaultMajor))(getAppArgs ret))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_CONTEXTUAL_RAW_INDEX_VALUES) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_ctorNumFields(out:source_class_ctor)=nf` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
     `ms:source_target_major list`;`c:num`;`(cv:constant_val,nf:num)`;`out:source_class_ctor`]SOURCE_CLASS_CTOR_FIELDS) THEN
    ASM_REWRITE_TAC[FST;SND] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
   `ms:source_target_major list`;`c:num`;`(cv:constant_val,nf:num)`;`out:source_class_ctor`;`ps:kexpr list`;`raw:kexpr`;
   `fs:kexpr list`;`body:kexpr`;`d:num`;`fvs:kexpr list`;`ret:kexpr`;`name:kname`;`rawUs:klevel list`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`phi:kname->num`;`sigma:num->V`;`base:num->V`;`xs:V list`]
    SOURCE_CLASS_DECLARED_RETURN_INDICES) THEN ASM_REWRITE_TAC[FST;SND] THEN ASM_MESON_TAC[]);;
let source_contextual_generated_indices_theorems=[
 "SOURCE_CONTEXTUAL_GENERATED_INDEX_VALUES",SOURCE_CONTEXTUAL_GENERATED_INDEX_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTEXTUAL GENERATED INDICES VERIFIED] %s\n%!" name)source_contextual_generated_indices_theorems;;
