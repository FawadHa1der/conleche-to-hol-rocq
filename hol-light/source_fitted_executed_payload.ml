(* The exact fitted predecessor payload follows actual declaration and
   selected constructor execution. Native certification uses the constructed
   static reading; arbitrary candidate values keep their separate reading. *)
open Con_leche;;
open Source_fitted_historical_payload;;
open Source_pass_selected_resolution;;
open Source_generated_call_data;;
let SOURCE_FITTED_EXECUTED_PAYLOAD = prove
 (`!S count data levels params member cval env phi tup rho g rd prefix c j fields target recOf us rhs x next out ds oldCalls pins fe mode p isRec pass native tys generated ca.
   source_retainedNames cval env next out /\
   env=source_flattenEnv(source_passEnv pass) /\ rd=source_passReading pass /\
   source_checkFullFold oldCalls pins source_fullEmpty ds=INR fe /\
   source_checkBlockPass(source_core mode)fe p isRec=INR pass /\
   source_natCertified S native env /\ source_wfCertified S native env /\
   source_classesNfs(source_core mode)out(source_passShape pass)tys(source_passTable pass)(source_passClasses pass)=INR generated /\
   MEM ca(source_majorCtors(source_getDefault generated(source_callClass rd c)source_defaultMajor)) /\
   source_classCtorOf(source_core mode)out(source_passShape pass)tys rd generated(source_callClass rd c)ca=INR x /\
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
  MP_TAC(SPECL[`ds:kdeclaration list`;`oldCalls:source_calls`;`pins:nat_pin_set list`;`fe:source_full_env`;
   `mode:source_mode`;`p:source_block_shape`;`isRec:bool`;`pass:source_block_pass`;`S:st_ops`;
   `native:kname->(kname->num)->V`;`out:kenv`;`tys:kexpr list`;`generated:source_target_major list`;
   `source_callClass rd c`;`ca:constant_val#num`;`x:source_class_ctor`]SOURCE_ACCEPTED_PASS_SELECTED_SIGNATURES) THEN
  REWRITE_TAC[GSYM(ASSUME `env=source_flattenEnv(source_passEnv pass)`);GSYM(ASSUME `rd=source_passReading pass`)] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MATCH_MP_TAC(SPEC_ALL SOURCE_FITTED_HISTORICAL_PAYLOAD) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_fitted_executed_payload_theorems=["SOURCE_FITTED_EXECUTED_PAYLOAD",SOURCE_FITTED_EXECUTED_PAYLOAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED EXECUTED PAYLOAD VERIFIED] %s\n%!" name)source_fitted_executed_payload_theorems;;
