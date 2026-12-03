(* A predecessor of the actual generated graph has an executed recursive
   row and successful IH opening. Successful rule generation rules out the
   call-data fallback before any semantic predecessor classification. *)
open Con_leche;;
open Source_generated_call_data;;
open Source_generated_rule_calls;;
open Source_generated_ih;;
open Source_fitted_class_graph;;
let SOURCE_GENERATED_CALL_EXECUTION = prove
 (`!S cval env phi tup rho g rd prefix c j fields target recOf us rhs x.
   source_callCtor g rd c j=x /\
   source_classGenRule g recOf us(source_callClass rd c)x=SOME rhs /\
   source_generatedCall S cval env phi tup rho(source_callData g rd)prefix c j fields target ==>
   ?fvs rest ws q args vs indices name.
    source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
    source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
    MEM q(source_ihRows x) /\ FST q<source_ctorNumFields x /\
    source_getDefault(source_ctorKinds x)(FST q)SourceFieldOrdinary=
     SourceFieldRecursive(FST(SND q))(SND(SND q)) /\
    source_ihParts g(FST(SND q))(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))
     (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,indices) /\
    recOf(FST(SND q))=SOME name /\
    source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)
     (source_readFields(LENGTH(source_genPrefix g)+source_ctorNumFields x)(MAP source_fvarTypeD vs))args /\
    target=source_callTarget S cval env phi tup rho(source_callRow g rd x fvs ws q)prefix fields args`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`recOf:num->kname option`;`us:klevel list`;
   `source_callClass rd c`;`x:source_class_ctor`;`rhs:kexpr`]SOURCE_GENERATED_RULE_CALL_ROWS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `rest:kexpr`
   (X_CHOOSE_THEN `ws:kexpr list` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `tup:num->V list->V`;`rho:num->V`;`g:source_class_gen`;`rd:source_class_read`;
   `c:num`;`j:num`;`x:source_class_ctor`;`fvs:kexpr list`;`rest:kexpr`;`ws:kexpr list`;
   `prefix:V list`;`fields:V list`;`target:V`]SOURCE_GENERATED_CALL_ROWS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(fun th->MP_TAC(EQ_MP th(ASSUME
   `source_generatedCall S cval env phi tup rho(source_callData g rd)prefix c j fields target`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num#num#num`(X_CHOOSE_THEN `args:V list` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o SPECL[`FST(q:num#num#num)`;`FST(SND(q:num#num#num))`;`SND(SND(q:num#num#num))`]) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vs:kexpr list`(X_CHOOSE_THEN `indices:kexpr list`
   (X_CHOOSE_THEN `name:kname` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`x:source_class_ctor`;`FST(q:num#num#num)`;`FST(SND(q:num#num#num))`;
   `SND(SND(q:num#num#num))`]SOURCE_IH_ROWS_MEMBER) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN(fun th->STRIP_ASSUME_TAC(EQ_MP th
   (ASSUME `MEM(q:num#num#num)(source_ihRows x)`))) THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`x:source_class_ctor`;`fvs:kexpr list`;
   `ws:kexpr list`;`q:num#num#num`;`vs:kexpr list`;`indices:kexpr list`]SOURCE_CALL_ROW_PARTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(LABEL_TAC "executed row")] THEN
  MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`rest:kexpr`;`ws:kexpr list`;`q:num#num#num`;
   `args:V list`;`vs:kexpr list`;`indices:kexpr list`;`name:kname`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  USE_THEN "executed row"(fun row->FIRST_ASSUM(fun th->ACCEPT_TAC(REWRITE_RULE[row;FST;SND]th))));;
let SOURCE_FITTED_PREDECESSOR_EXECUTION = prove
 (`!S count data levels params member cval env phi tup rho g rd prefix c j fields target recOf us rhs x.
   SetTheory S /\ source_callCtor g rd c j=x /\
   source_classGenRule g recOf us(source_callClass rd c)x=SOME rhs /\
   st_mem S target(source_fittedClassPredecessors S count data levels params member
    (source_generatedCall S cval env phi tup rho(source_callData g rd)prefix)(c,(j,fields))) ==>
   st_mem S target(source_fittedClassUnion S count data levels params member) /\
   ?fvs rest ws q args vs indices name.
    source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
    source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
    MEM q(source_ihRows x) /\ FST q<source_ctorNumFields x /\
    source_getDefault(source_ctorKinds x)(FST q)SourceFieldOrdinary=
     SourceFieldRecursive(FST(SND q))(SND(SND q)) /\
    source_ihParts g(FST(SND q))(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))
     (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,indices) /\
    recOf(FST(SND q))=SOME name /\
    source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)
     (source_readFields(LENGTH(source_genPrefix g)+source_ctorNumFields x)(MAP source_fvarTypeD vs))args /\
    target=source_callTarget S cval env phi tup rho(source_callRow g rd x fvs ws q)prefix fields args`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SIMP_RULE[ASSUME `SetTheory S`;SOURCE_FITTED_CLASS_PREDECESSORS_MEMBER;FST;SND]
   (ASSUME `st_mem S target(source_fittedClassPredecessors S count data levels params member
   (source_generatedCall S cval env phi tup rho(source_callData g rd)prefix)(c,(j,fields)))`)) THEN STRIP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `tup:num->V list->V`;`rho:num->V`;`g:source_class_gen`;`rd:source_class_read`;`prefix:V list`;
   `c:num`;`j:num`;`fields:V list`;`target:V`;`recOf:num->kname option`;`us:klevel list`;
   `rhs:kexpr`;`x:source_class_ctor`]SOURCE_GENERATED_CALL_EXECUTION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_generated_predecessor_execution_theorems=[
 "SOURCE_GENERATED_CALL_EXECUTION",SOURCE_GENERATED_CALL_EXECUTION;
 "SOURCE_FITTED_PREDECESSOR_EXECUTION",SOURCE_FITTED_PREDECESSOR_EXECUTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED PREDECESSOR EXECUTION VERIFIED] %s\n%!" name)source_generated_predecessor_execution_theorems;;
