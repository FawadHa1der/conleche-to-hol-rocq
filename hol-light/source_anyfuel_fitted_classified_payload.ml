(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_fitted_executed_payload;;
open Source_anyfuel_prefix;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_class_fields;;
open Source_field_open_images;;
open Source_member_holes;;
open Source_nest_context;;
open Source_positivity_classified_typed_execution;;
open Source_positivity_selected_field_frame;;

let SOURCE_ANYFUEL_FITTED_CLASSIFIED_PAYLOAD = prove
 (`!S count data levels graphParams member cval normalEnv phi tup baseRho g rd prefix c j fields pred recOf recLevels rhs x next genEnv declarations. !oldCalls:source_calls. !pins fe mode anyFuel inputShape isRec pass native tys generated cv nf ctx prog hi crest ks nds body roots candidate keyUs keyArgs reference.
   source_retainedNames cval normalEnv next genEnv /\
   normalEnv=source_flattenEnv(source_passEnv pass) /\ rd=source_passReading pass /\
   source_anyFuelPrefix declarations pins fe /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe inputShape isRec=INR pass /\
   source_natCertified S native normalEnv /\ source_wfCertified S native normalEnv /\
   source_classesNfs(source_pureKnot mode anyFuel)genEnv(source_passShape pass)tys(source_passTable pass)(source_passClasses pass)=INR generated /\
   MEM (cv,nf)(source_majorCtors(source_getDefault generated(source_callClass rd c)source_defaultMajor)) /\
   source_classCtorOf(source_pureKnot mode anyFuel)genEnv(source_passShape pass)tys rd generated(source_callClass rd c)(cv,nf)=INR x /\
   SetTheory S /\ source_callCtor g rd c j=x /\
   source_classGenRule g recOf recLevels(source_callClass rd c)x=SOME rhs /\
   LENGTH(fields:V list)=source_ctorNumFields x /\
   st_mem S pred(source_fittedClassPredecessors S count data levels graphParams member
    (source_generatedCall S next genEnv phi tup baseRho(source_callData g rd)prefix)(c,(j,fields))) /\
   source_callsSound S cval normalEnv phi(source_pureKnot mode anyFuel) /\ source_whnfFrames(source_pureKnot mode anyFuel)normalEnv /\
   source_posDeriv(source_pureKnot mode anyFuel)normalEnv ctx(SourcePosTele prog hi nf 0 crest ks nds body)roots /\
   source_framedTypeAt S cval normalEnv phi candidate hi crest /\
   source_spineFit S cval normalEnv phi candidate(source_readFields hi nds)fields /\
   MEM(source_nestCtorNf ctx prog hi keyUs keyArgs cv nds body)
    (FILTER(\e. source_nfCtor e=cv_name cv)(source_majorNfs(source_getDefault generated(source_callClass rd c)source_defaultMajor))) /\
   source_fvarRange(source_ctorWalked x)<=source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass) /\
   source_fvarRange(source_nfType(source_nestCtorNf ctx prog hi keyUs keyArgs cv nds body))<=
    source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass) /\
   (!t. LENGTH(source_majorOpeners(source_getDefault generated t source_defaultMajor))<=
    source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass)) /\
   hi=source_hiAt ctx(LENGTH prog) /\ source_nestStackClosed prog /\ source_nestStackRange ctx prog /\
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   source_ctxNumParams ctx<=LENGTH(source_genPrefix g) /\ source_memberNames(source_passShape pass)=source_ctxNames ctx /\
   reference=source_readbackFrame S cval normalEnv phi(source_nestHoleImg ctx prog)hi
    (LENGTH(source_genPrefix g))(source_consValues prefix baseRho) /\
   source_agreeOff(source_closedHoles hi(source_ctxNumParams ctx)hi)reference candidate ==>
   st_mem S pred(source_fittedClassUnion S count data levels graphParams member) /\
   ?fvs rest ws q args vs indices result name nd raw leaf tele leafR es field.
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
    source_spineFit S cval normalEnv phi(source_consValues(APPEND prefix fields)baseRho)
     (source_readFields(LENGTH(source_genPrefix g)+source_ctorNumFields x)(MAP source_fvarTypeD vs))args /\
    pred=c_unionTagged(st_core S)(source_callRecursor rd(FST(SND q)))
     (tup(source_callRecursor rd(FST(SND q)))
      (MAP(\a. interp S cval normalEnv(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x+LENGTH(vs:kexpr list))a)phi
       (source_consValues args(source_consValues(APPEND prefix fields)baseRho)))indices))
     (spine_apps S(EL(FST q)fields)args) /\
    LENGTH(vs:kexpr list)=LENGTH(args:V list) /\ FST q<LENGTH fields /\
    source_nthOption nds(FST q)=SOME nd /\
    source_posOpenedPath(source_pureKnot mode anyFuel)normalEnv ctx prog(hi+FST q)raw nd(SND(SND q))leaf /\
    source_posScopedPath ctx prog(hi+FST q)nd((hi+FST q)+LENGTH args)leaf /\
    source_posFieldLeaf ctx prog leaf roots /\
    source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
    source_framedTypeAt S cval normalEnv phi
     (source_consValues args(source_consValues(source_take(FST q)fields)candidate))((hi+FST q)+LENGTH args)leaf /\
    st_mem S(spine_apps S(EL(FST q)fields)args)
     (interp S cval normalEnv(source_readAt((hi+FST q)+LENGTH args)leaf)phi
      (source_consValues args(source_consValues(source_take(FST q)fields)candidate))) /\
    source_stripPis(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))=SOME(tele,leafR) /\
    LENGTH tele=SND(SND q) /\
    source_classLeafAt(source_getDefault generated(FST(SND q))source_defaultMajor)leafR /\
    source_nthOption es(FST q)=SOME field /\
    source_targetK53(source_pureKnot mode anyFuel)genEnv(source_passShape pass)tys
     (source_getDefault generated(FST(SND q))source_defaultMajor)tele leafR field=INR T /\
    source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars
     (source_fieldOpenImages(source_nestHoleImg ctx prog)hi(LENGTH(source_genPrefix g)))nd) /\
    (!i h. source_fieldOpenImages(source_nestHoleImg ctx prog)hi(LENGTH(source_genPrefix g))i=SOME h ==> source_bvarBound h=0) /\
    (!i. i<hi ==> source_fieldOpenImages(source_nestHoleImg ctx prog)hi(LENGTH(source_genPrefix g))i=source_nestHoleImg ctx prog i) /\
    source_partialImages S cval normalEnv phi
     (source_fieldOpenImages(source_fieldOpenImages(source_nestHoleImg ctx prog)hi(LENGTH(source_genPrefix g)))
       (hi+FST q)(LENGTH(source_genPrefix g)+LENGTH fields))
     ((hi+FST q)+LENGTH args)((LENGTH(source_genPrefix g)+LENGTH fields)+LENGTH args)
     (source_consValues args(source_consValues(source_take(FST q)fields)reference))
     (source_consValues args(source_consValues fields(source_consValues prefix baseRho))) /\
    source_agreeOff(source_closedHoles((hi+FST q)+LENGTH args)(source_ctxNumParams ctx)hi)
     (source_consValues args(source_consValues(source_take(FST q)fields)reference))
     (source_consValues args(source_consValues(source_take(FST q)fields)candidate))`,

  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(source_classified_typed_execution_spec SOURCE_ANYFUEL_FITTED_EXECUTED_PAYLOAD
   ["env",`normalEnv:kenv`;"rho",`baseRho:num->V`;"out",`genEnv:kenv`;"p",`inputShape:source_block_shape`;
    "ds",`declarations:kdeclaration list`;"us",`recLevels:klevel list`;"target",`pred:V`;
    "params",`graphParams:num->num->V`;"ca",`(cv:constant_val,nf:num)`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `rest:kexpr`(X_CHOOSE_THEN `ws:kexpr list`
    (X_CHOOSE_THEN `q:num#num#num`(X_CHOOSE_THEN `args:V list`(X_CHOOSE_THEN `vs:kexpr list`
     (X_CHOOSE_THEN `indices:kexpr list`(X_CHOOSE_THEN `result:kexpr`
      (X_CHOOSE_THEN `name:kname` STRIP_ASSUME_TAC)))))))))) THEN
  SUBGOAL_THEN `FST(q:num#num#num)<LENGTH(fields:V list)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `LENGTH(fields:V list)=source_ctorNumFields x`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`genEnv:kenv`;`source_passShape pass`;`tys:kexpr list`;`rd:source_class_read`;
   `generated:source_target_major list`;`source_callClass rd c`;`(cv:constant_val,nf:num)`;`x:source_class_ctor`]
   SOURCE_CLASS_CTOR_FIELDS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[FST;SND] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_ctorKinds x)(FST(q:num#num#num))=
   SOME(SourceFieldRecursive(FST(SND q))(SND(SND q)))` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_getDefault(source_ctorKinds x)(FST(q:num#num#num))SourceFieldOrdinary=
      SourceFieldRecursive(FST(SND q))(SND(SND q))`) THEN
    REWRITE_TAC[SOURCE_GET_DEFAULT;SOURCE_NTH_OPTION;
     ASSUME `LENGTH(source_ctorKinds x)=nf`;GSYM(ASSUME `source_ctorNumFields x=nf`);
     ASSUME `FST(q:num#num#num)<source_ctorNumFields x`] THEN SIMP_TAC[];ALL_TAC] THEN
  MP_TAC(source_classified_typed_execution_spec SOURCE_POS_SELECTED_FIELD_FRAME
   ["env",`normalEnv:kenv`;"base",`hi:num`;"fd",`LENGTH(source_genPrefix g)`;
    "rho",`candidate:num->V`;"target",`source_consValues(prefix:V list)baseRho`;"i",`FST(q:num#num#num)`]) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval normalEnv phi(source_consValues fields(source_consValues prefix baseRho))
   (source_readFields(LENGTH(source_genPrefix g)+LENGTH fields)(MAP source_fvarTypeD vs))args` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `LENGTH(fields:V list)=source_ctorNumFields x`;GSYM SOURCE_CONS_VALUES_APPEND] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_openPisAtFvars(SND(SND(q:num#num#num)))(source_getDefault ws(FST q)(EBVar 0))
   (LENGTH(source_genPrefix g)+LENGTH(fields:V list))=SOME(vs,result)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `LENGTH(fields:V list)=source_ctorNumFields x`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(source_classified_typed_execution_spec SOURCE_POS_CLASSIFIED_TYPED_EXECUTION
   ["rho",`candidate:num->V`;"values",`fields:V list`;"r",`source_pureKnot mode anyFuel`;"env",`genEnv:kenv`;
    "p",`source_passShape pass`;"ms",`generated:source_target_major list`;"c",`source_callClass rd c`;
    "out",`x:source_class_ctor`;"j",`FST(q:num#num#num)`;"t",`FST(SND(q:num#num#num))`;
    "k",`SND(SND(q:num#num#num))`;"fd",`LENGTH(source_genPrefix g)`;"ys",`fvs:kexpr list`;
    "result",`rest:kexpr`;"us",`keyUs:klevel list`;"ds",`keyArgs:kexpr list`;
    "last",`result:kexpr`;"target",`source_consValues(prefix:V list)baseRho`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
   FIRST_ASSUM(fun th->ACCEPT_TAC(SPEC `FST(SND(q:num#num#num))` th));ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nd:kexpr`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `leaf:kexpr`
   (X_CHOOSE_THEN `tele:kexpr list`(X_CHOOSE_THEN `leafR:kexpr`(X_CHOOSE_THEN `es:kexpr list`
    (X_CHOOSE_THEN `field:kexpr` STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `LENGTH(tele:kexpr list)=SND(SND(q:num#num#num))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`SND(SND(q:num#num#num))`;`source_getDefault ws(FST(q:num#num#num))(EBVar 0)`;
     `tele:kexpr list`;`leafR:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(vs:kexpr list)=LENGTH(args:V list)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `LENGTH(args:V list)=SND(SND(q:num#num#num))`] THEN
    MP_TAC(SPECL[`SND(SND(q:num#num#num))`;`source_getDefault ws(FST(q:num#num#num))(EBVar 0)`;
     `LENGTH(source_genPrefix g)+source_ctorNumFields x`;`vs:kexpr list`;`result:kexpr`]SOURCE_OPEN_PIS_LENGTH) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `!i h. source_fieldOpenImages(source_nestHoleImg ctx prog)hi(LENGTH(source_genPrefix g))i=SOME h ==>
    source_bvarBound h=0` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FIELD_OPEN_IMAGES_CLOSED THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`rest:kexpr`;`ws:kexpr list`;`q:num#num#num`;`args:V list`;`vs:kexpr list`;
   `indices:kexpr list`;`result:kexpr`;`name:kname`;`nd:kexpr`;`raw:kexpr`;`leaf:kexpr`;`tele:kexpr list`;
   `leafR:kexpr`;`es:kexpr list`;`field:kexpr`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(REWRITE_TAC[ASSUME `LENGTH(args:V list)=SND(SND(q:num#num#num))`] THEN FIRST_ASSUM ACCEPT_TAC) THEN
  SIMP_TAC[SOURCE_FIELD_OPEN_IMAGES]);;
let source_anyfuel_fitted_classified_payload_theorems=[
 "SOURCE_ANYFUEL_FITTED_CLASSIFIED_PAYLOAD",SOURCE_ANYFUEL_FITTED_CLASSIFIED_PAYLOAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_fitted_classified_payload_theorems;;
