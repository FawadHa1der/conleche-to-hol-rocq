(* Actual fitted predecessors execute in the constructor-installed state.
   Their original annotated field support transports the exact argument
   fit and index readings back to the historical candidate model. *)
open Con_leche;;
open Source_fitted_predecessor_payload;;
open Source_generated_field_resolution;;
open Source_executed_ih_retained_readings;;
let SOURCE_FITTED_HISTORICAL_PAYLOAD = prove
 (`!S count data levels params member cval env phi tup rho g rd prefix c j fields target recOf us rhs x next out.
   source_retainedNames cval env next out /\
   source_constsResolve env(source_ctorDeclared x) /\ source_constsResolve env(source_ctorWalked x) /\
   SetTheory S /\ source_callCtor g rd c j=x /\
   source_classGenRule g recOf us(source_callClass rd c)x=SOME rhs /\
   LENGTH(fields:V list)=source_ctorNumFields x /\
   st_mem S target(source_fittedClassPredecessors S count data levels params member
    (source_generatedCall S next out phi tup rho(source_callData g rd)prefix)(c,(j,fields))) ==>
   st_mem S target(source_fittedClassUnion S count data levels params member) /\
   ?fvs rest ws q args vs indices result name.
    source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
    source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
    MEM q(source_ihRows x) /\ FST q<source_ctorNumFields x /\
    source_getDefault(source_ctorKinds x)(FST q)SourceFieldOrdinary=
     SourceFieldRecursive(FST(SND q))(SND(SND q)) /\
    source_ihParts g(FST(SND q))(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))
     (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,indices) /\
    source_openPisAtFvars(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))
     (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,result) /\
    recOf(FST(SND q))=SOME name /\ LENGTH(args:V list)=SND(SND q) /\
    source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)
     (source_readFields(LENGTH(source_genPrefix g)+source_ctorNumFields x)(MAP source_fvarTypeD vs))args /\
    target=c_unionTagged(st_core S)(source_callRecursor rd(FST(SND q)))
     (tup(source_callRecursor rd(FST(SND q)))
      (MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x+LENGTH(vs:kexpr list))a)phi
       (source_consValues args(source_consValues(APPEND prefix fields)rho)))indices))
     (spine_apps S(EL(FST q)fields)args)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL(List.map(fun v->match fst(dest_var v)with
   | "cval"->`next:kname->(kname->num)->V` | "env"->`out:kenv` | _->v)
   (fst(strip_forall(concl SOURCE_FITTED_PREDECESSOR_PAYLOAD))))SOURCE_FITTED_PREDECESSOR_PAYLOAD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `rest:kexpr`(X_CHOOSE_THEN `ws:kexpr list`
     (X_CHOOSE_THEN `q:num#num#num`(X_CHOOSE_THEN `args:V list`(X_CHOOSE_THEN `vs:kexpr list`
      (X_CHOOSE_THEN `indices:kexpr list`(X_CHOOSE_THEN `result:kexpr`
       (X_CHOOSE_THEN `name:kname` STRIP_ASSUME_TAC))))))))))] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`x:source_class_ctor`;`env:kenv`;`fvs:kexpr list`;`rest:kexpr`;
   `ws:kexpr list`;`FST(q:num#num#num)`]SOURCE_GENERATED_OPENED_FIELDS_RESOLVED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`FST(SND(q:num#num#num))`;`SND(SND(q:num#num#num))`;
   `source_getDefault ws(FST(q:num#num#num))(EBVar 0)`;`LENGTH(source_genPrefix g)+source_ctorNumFields x`;
   `vs:kexpr list`;`indices:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
   `next:kname->(kname->num)->V`;`out:kenv`;`phi:kname->num`;
   `source_consValues(APPEND(prefix:V list)fields)rho`;`args:V list`]SOURCE_EXECUTED_IH_RETAINED_READINGS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(CONJUNCTS_THEN2(fun th->ASSUME_TAC(MATCH_MP(fst(EQ_IMP_RULE th))(ASSUME
    `source_spineFit S next out phi(source_consValues(APPEND(prefix:V list)fields)rho)
     (source_readFields(LENGTH(source_genPrefix g)+source_ctorNumFields x)(MAP source_fvarTypeD vs))args`)))(K ALL_TAC))] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`FST(SND(q:num#num#num))`;`SND(SND(q:num#num#num))`;
   `source_getDefault ws(FST(q:num#num#num))(EBVar 0)`;`LENGTH(source_genPrefix g)+source_ctorNumFields x`;
   `vs:kexpr list`;`indices:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
   `next:kname->(kname->num)->V`;`out:kenv`;`phi:kname->num`;
   `source_consValues args(source_consValues(APPEND(prefix:V list)fields)rho)`;`args:V list`]
   SOURCE_EXECUTED_IH_RETAINED_READINGS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN `target=c_unionTagged(st_core S)(source_callRecursor rd(FST(SND(q:num#num#num))))
    (tup(source_callRecursor rd(FST(SND q)))
     (MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x+LENGTH(vs:kexpr list))a)phi
      (source_consValues args(source_consValues(APPEND prefix fields)rho)))indices))
    (spine_apps S(EL(FST q)fields)args)` ASSUME_TAC THENL
   [REWRITE_TAC[ADD_ASSOC] THEN REWRITE_TAC[GSYM(REWRITE_RULE[ADD_ASSOC](ASSUME
    `MAP(\a. interp S next out(source_readAt((LENGTH(source_genPrefix g)+source_ctorNumFields x)+LENGTH(vs:kexpr list))a)phi
      (source_consValues args(source_consValues(APPEND(prefix:V list)fields)rho)))indices=
     MAP(\a. interp S cval env(source_readAt((LENGTH(source_genPrefix g)+source_ctorNumFields x)+LENGTH(vs:kexpr list))a)phi
      (source_consValues args(source_consValues(APPEND prefix fields)rho)))indices`))] THEN FIRST_ASSUM(fun th->ACCEPT_TAC(REWRITE_RULE[ADD_ASSOC]th));ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`rest:kexpr`;`ws:kexpr list`;`q:num#num#num`;`args:V list`;
   `vs:kexpr list`;`indices:kexpr list`;`result:kexpr`;`name:kname`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_fitted_historical_payload_theorems=["SOURCE_FITTED_HISTORICAL_PAYLOAD",SOURCE_FITTED_HISTORICAL_PAYLOAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED HISTORICAL PAYLOAD VERIFIED] %s\n%!" name)source_fitted_historical_payload_theorems;;
