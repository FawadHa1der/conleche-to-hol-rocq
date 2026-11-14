(* A successful constructor visit retains one exact source crest before
   quantifying over arbitrary satisfied source parameter/hole valuations. *)
open Con_leche;;
open Source_ctor_field_equality;;
open Source_ctor_opened_tail;;
let SOURCE_CTOR_DOMAIN_READING = new_definition
 `source_ctorDomainReading S cval env phi hi us ds names holes
    (c:constant_val#num)(q:source_nest_kind list#kexpr) <=>
   ?crest. source_nestCrest names us ds holes
     (source_instantiateLevels(cv_lparams(FST c))us(cv_type(FST c)))=SOME crest /\
    (?fvs result. source_openPisAtFvars(SND c)crest hi=SOME(fvs,result)) /\
    (!rho fvs result. GSat S cval env(source_variableContext(APPEND ds holes))phi rho /\
      source_openPisAtFvars(SND c)crest hi=SOME(fvs,result) ==>
     source_fieldsEqual S cval env phi rho(source_readCtorFields hi(SND c)(SND q))
       (source_readFields hi(MAP source_fvarTypeD fvs)))`;;
let SOURCE_VISITED_CTOR_DOMAIN_READING = prove
 (`!S cval phi ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st'.
   SetTheory S /\ source_callsSound S cval env phi r /\
   LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
   source_boundVariables(APPEND ds holes) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') ==>
   source_ctorDomainReading S cval env phi hi us ds names holes(cv,nf)(ks,closed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
   `\crest. source_nestPos r env ctx((fuel:kexpr->num)crest)`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;
   `ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;
   `st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;`outs:(source_nest_kind list#kexpr)list`;
   `st':source_nest_state`]SOURCE_NEST_CTOR_OPENED_TAIL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `fvs:kexpr list`
   (X_CHOOSE_THEN `result:kexpr` STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[SOURCE_CTOR_DOMAIN_READING;FST;SND] THEN EXISTS_TAC `crest:kexpr` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`vs:kexpr list`;`tail:kexpr`] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`ctx:source_nest_ctx`;`r:source_calls`;
   `env:kenv`;`fuel:kexpr->num`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;
   `holes:kexpr list`;`cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;
   `closed:kexpr`;`outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`;`rho:num->V`]
   SOURCE_CONTEXTUAL_CTOR_FIELD_EQUALITY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `actual:kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `actual:kexpr=crest` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ASM_MESON_TAC[]]);;
let SOURCE_CTOR_DOMAIN_FIT = prove
 (`!S cval env phi hi us ds names holes c q rho crest fvs result.
   source_ctorDomainReading S cval env phi hi us ds names holes c q /\
   source_nestCrest names us ds holes
    (source_instantiateLevels(cv_lparams(FST c))us(cv_type(FST c)))=SOME crest /\
   GSat S cval env(source_variableContext(APPEND ds holes))phi rho /\
   source_openPisAtFvars(SND c)crest hi=SOME(fvs,result) ==>
   !xs. source_spineFit S cval env phi rho(source_readCtorFields hi(SND c)(SND q))xs <=>
    source_spineFit S cval env phi rho(source_readFields hi(MAP source_fvarTypeD fvs))xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_ctorDomainReading S cval env phi hi us ds names holes c q` THEN
  REWRITE_TAC[SOURCE_CTOR_DOMAIN_READING] THEN
  DISCH_THEN(X_CHOOSE_THEN `actual:kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `actual:kexpr=crest` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_FIELDS_EQUAL_SPINE THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `result:kexpr` THEN ASM_REWRITE_TAC[]);;
let source_ctor_domain_reading_theorems=[
 "SOURCE_VISITED_CTOR_DOMAIN_READING",SOURCE_VISITED_CTOR_DOMAIN_READING;
 "SOURCE_CTOR_DOMAIN_FIT",SOURCE_CTOR_DOMAIN_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CTOR DOMAIN READING VERIFIED] %s\n%!" name)source_ctor_domain_reading_theorems;;
