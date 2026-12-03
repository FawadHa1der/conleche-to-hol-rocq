(* An actual predecessor is an applied constructor field at the exact
   executed callee tag and index vector. No prior induction-hypothesis
   values, selected-row callback, or true-carrier fit is supplied. *)
open Con_leche;;
open Source_generated_predecessor_execution;;
open Source_generated_recursive_payload;;
open Source_generated_call_data;;
open Source_class_generate;;
open Source_block_telescope;;
open Source_block_shape;;
open Source_nest_syntax;;
open Source_hole_spines;;
open Source_hole_telescope;;
let SOURCE_FITTED_PREDECESSOR_PAYLOAD = prove
 (`!S count data levels params member cval env phi tup rho g rd prefix c j fields target recOf us rhs x.
   SetTheory S /\ source_callCtor g rd c j=x /\
   source_classGenRule g recOf us(source_callClass rd c)x=SOME rhs /\
   LENGTH(fields:V list)=source_ctorNumFields x /\
   st_mem S target(source_fittedClassPredecessors S count data levels params member
    (source_generatedCall S cval env phi tup rho(source_callData g rd)prefix)(c,(j,fields))) ==>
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
      (MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x+LENGTH vs)a)phi
       (source_consValues args(source_consValues(APPEND prefix fields)rho)))indices))
     (spine_apps S(EL(FST q)fields)args)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_FITTED_PREDECESSOR_EXECUTION)))
   SOURCE_FITTED_PREDECESSOR_EXECUTION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `rest:kexpr`(X_CHOOSE_THEN `ws:kexpr list`
    (X_CHOOSE_THEN `q:num#num#num`(X_CHOOSE_THEN `args:V list`(X_CHOOSE_THEN `vs:kexpr list`
     (X_CHOOSE_THEN `indices:kexpr list`(X_CHOOSE_THEN `name:kname` STRIP_ASSUME_TAC))))))))) THEN
  MP_TAC(REWRITE_RULE[SOURCE_IH_PARTS;SOURCE_OPTION_BIND_SOME;EXISTS_PAIR_THM;FST;SND;
   injectivity "option";PAIR_EQ](ASSUME
   `source_ihParts g(FST(SND q))(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))
    (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,indices)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `opened:kexpr list`(X_CHOOSE_THEN `result:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_openPisAtFvars(SND(SND(q:num#num#num)))(source_getDefault ws(FST q)(EBVar 0))
   (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,result)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(vs:kexpr list)=SND(SND(q:num#num#num))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`SND(SND(q:num#num#num))`;`source_getDefault ws(FST(q:num#num#num))(EBVar 0)`;
     `LENGTH(source_genPrefix g)+source_ctorNumFields x`;`vs:kexpr list`;`result:kexpr`]SOURCE_OPEN_PIS_LENGTH) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(args:V list)=SND(SND(q:num#num#num))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_readFields(LENGTH(source_genPrefix g)+source_ctorNumFields x)(MAP source_fvarTypeD vs)`;
     `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
     `source_consValues(APPEND(prefix:V list)fields)rho`;
     `args:V list`]SOURCE_SPINE_FIT_LENGTH) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP]];ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_GENERATED_CALL_TARGET_PAYLOAD)))
   SOURCE_GENERATED_CALL_TARGET_PAYLOAD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`rest:kexpr`;`ws:kexpr list`;`q:num#num#num`;`args:V list`;
   `vs:kexpr list`;`indices:kexpr list`;`result:kexpr`;`name:kname`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRANS_TAC EQ_TRANS `source_callTarget S cval env phi tup rho(source_callRow g rd x fvs ws q)prefix fields args` THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_fitted_predecessor_payload_theorems=["SOURCE_FITTED_PREDECESSOR_PAYLOAD",SOURCE_FITTED_PREDECESSOR_PAYLOAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED PREDECESSOR PAYLOAD VERIFIED] %s\n%!" name)source_fitted_predecessor_payload_theorems;;
