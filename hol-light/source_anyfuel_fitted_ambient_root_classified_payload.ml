(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_fitted_classified_payload;;
open Source_anyfuel_prefix;;
open Source_class_normal_range;;
open Source_nested_image_closure;;
open Source_positivity_ambient_root_fitted_telescope;;
open Source_positivity_classified_typed_execution;;
open Source_positivity_ctor_execution;;
open Source_positivity_root_matched_class_ctor;;
open Source_restored_range;;

let SOURCE_ANYFUEL_FITTED_AMBIENT_ROOT_CLASSIFIED_PAYLOAD = prove
 (`!S count data levels graphParams member cval normalEnv phi rootPhi tup baseRho g rd prefix c j fields pred recOf recLevels rhs x next genEnv declarations. !oldCalls:source_calls. !pins fe mode anyFuel inputShape isRec pass native tys generated cv nf ctx roots candidate reference D holes initial X m idx fs cs css.
   source_retainedNames cval normalEnv next genEnv /\
   normalEnv=source_flattenEnv(source_passEnv pass) /\
   rd=source_passReading pass /\
   source_anyFuelPrefix declarations pins fe /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe inputShape isRec=INR pass /\
   source_natCertified S native normalEnv /\
   source_wfCertified S native normalEnv /\
   source_classesNfs(source_pureKnot mode anyFuel)genEnv(source_passShape pass)tys(source_passTable pass)(source_passClasses pass)=INR generated /\
   MEM (cv,nf)(source_majorCtors(source_getDefault generated(source_callClass rd c)source_defaultMajor)) /\
   source_classCtorOf(source_pureKnot mode anyFuel)genEnv(source_passShape pass)tys rd generated(source_callClass rd c)(cv,nf)=INR x /\
   SetTheory S /\
   source_callCtor g rd c j=x /\
   source_classGenRule g recOf recLevels(source_callClass rd c)x=SOME rhs /\
   LENGTH(fields:V list)=source_ctorNumFields x /\
   st_mem S pred(source_fittedClassPredecessors S count data levels graphParams member
    (source_generatedCall S next genEnv phi tup baseRho(source_callData g rd)prefix)(c,(j,fields))) /\
   source_callsSound S cval normalEnv phi(source_pureKnot mode anyFuel) /\
   source_whnfFrames(source_pureKnot mode anyFuel)normalEnv /\
   source_fvarRange(source_ctorWalked x)<=source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass) /\
   (!t. LENGTH(source_majorOpeners(source_getDefault generated t source_defaultMajor))<=
    source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass)) /\
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   source_ctxNumParams ctx<=LENGTH(source_genPrefix g) /\
   source_memberNames(source_passShape pass)=source_ctxNames ctx /\
   reference=source_readbackFrame S cval normalEnv phi(source_nestHoleImg ctx ([]:source_nest_hole list))(source_hiAt ctx 0)
    (LENGTH(source_genPrefix g))(source_consValues prefix baseRho) /\
   source_agreeOff(source_closedHoles (source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0))reference candidate /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval normalEnv /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH(source_lfpLparams D)=LENGTH(cv_lparams cv) /\
   source_lfpNames D=source_ctxNames ctx /\ source_lfpLparams D=source_ctxLps ctx /\
   LENGTH(source_lfpParams D)=LENGTH(source_ctxParams ctx) /\
   rootPhi=Level_substFn phi(source_lfpLparams D)(MAP LParam(source_lfpLparams D)) /\
   source_lfpParamSat S D rootPhi initial /\
   c_inTupleSpace(st_core S)(source_lfpLevel D rootPhi)(source_lfpWidth D)(source_lfpIndexSpace S D rootPhi initial)X /\
   source_ctxNames ctx=source_memberNames (source_passShape pass) /\ m<LENGTH(source_ctxNames ctx) /\
   source_nthOption(source_ms_ctors(source_blockMemberAt (source_passShape pass) m))j=SOME(cv,nf) /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_posDeriv (source_pureKnot mode anyFuel) normalEnv ctx(SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))
    (source_ctxParams ctx)(source_ctxNames ctx)holes cs)roots /\
   MEM(cv,nf)cs /\
   source_lfpCtorRawSyntax cv /\
   LENGTH(source_ctxNames ctx)=LENGTH(holes:kexpr list) /\
   source_hiAt ctx 0=LENGTH(APPEND(source_ctxParams ctx)holes) /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   candidate=source_lfpFrame S D rootPhi initial X /\
   GSat S cval normalEnv(source_variableContext(APPEND(source_ctxParams ctx)holes))phi candidate /\
   source_lfpFit S D rootPhi initial X m idx j fields /\
   source_posRootRecords(source_pureKnot mode anyFuel)normalEnv ctx holes css(source_passTable pass) /\
   MEM cs css /\
   MEM(source_getDefault generated(source_callClass rd c)source_defaultMajor)generated /\
   source_targetClassMatch(source_pureKnot mode anyFuel)genEnv(source_passShape pass)tys
    (source_majorOpeners(source_getDefault generated(source_callClass rd c)source_defaultMajor))
    (source_majorLevels(source_getDefault generated(source_callClass rd c)source_defaultMajor))
    (source_majorArgs(source_getDefault generated(source_callClass rd c)source_defaultMajor))
    (MAP LParam(source_ctxLps ctx))(MAP(source_replaceFVars(source_nestHoleImg ctx []))(source_ctxParams ctx))=INR T /\
   ALL(\e. source_fvarRange(source_nfType e)<=source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass))(source_passTable pass) ==>
   st_mem S pred(source_fittedClassUnion S count data levels graphParams member) /\
   ?nds fvs rest ws q args vs indices result name nd raw leaf tele leafR es field.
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
    source_posOpenedPath(source_pureKnot mode anyFuel)normalEnv ctx ([]:source_nest_hole list)((source_hiAt ctx 0)+FST q)raw nd(SND(SND q))leaf /\
    source_posScopedPath ctx ([]:source_nest_hole list)((source_hiAt ctx 0)+FST q)nd(((source_hiAt ctx 0)+FST q)+LENGTH args)leaf /\
    source_posFieldLeaf ctx ([]:source_nest_hole list) leaf roots /\
    source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx 0)leaf /\
    source_framedTypeAt S cval normalEnv phi
     (source_consValues args(source_consValues(source_take(FST q)fields)candidate))(((source_hiAt ctx 0)+FST q)+LENGTH args)leaf /\
    st_mem S(spine_apps S(EL(FST q)fields)args)
     (interp S cval normalEnv(source_readAt(((source_hiAt ctx 0)+FST q)+LENGTH args)leaf)phi
      (source_consValues args(source_consValues(source_take(FST q)fields)candidate))) /\
    source_stripPis(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))=SOME(tele,leafR) /\
    LENGTH tele=SND(SND q) /\
    source_classLeafAt(source_getDefault generated(FST(SND q))source_defaultMajor)leafR /\
    source_nthOption es(FST q)=SOME field /\
    source_targetK53(source_pureKnot mode anyFuel)genEnv(source_passShape pass)tys
     (source_getDefault generated(FST(SND q))source_defaultMajor)tele leafR field=INR T /\
    source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars
     (source_fieldOpenImages(source_nestHoleImg ctx ([]:source_nest_hole list))(source_hiAt ctx 0)(LENGTH(source_genPrefix g)))nd) /\
    (!i h. source_fieldOpenImages(source_nestHoleImg ctx ([]:source_nest_hole list))(source_hiAt ctx 0)(LENGTH(source_genPrefix g))i=SOME h ==> source_bvarBound h=0) /\
    (!i. i<(source_hiAt ctx 0) ==> source_fieldOpenImages(source_nestHoleImg ctx ([]:source_nest_hole list))(source_hiAt ctx 0)(LENGTH(source_genPrefix g))i=source_nestHoleImg ctx ([]:source_nest_hole list) i) /\
    source_partialImages S cval normalEnv phi
     (source_fieldOpenImages(source_fieldOpenImages(source_nestHoleImg ctx ([]:source_nest_hole list))(source_hiAt ctx 0)(LENGTH(source_genPrefix g)))
       ((source_hiAt ctx 0)+FST q)(LENGTH(source_genPrefix g)+LENGTH fields))
     (((source_hiAt ctx 0)+FST q)+LENGTH args)((LENGTH(source_genPrefix g)+LENGTH fields)+LENGTH args)
     (source_consValues args(source_consValues(source_take(FST q)fields)reference))
     (source_consValues args(source_consValues fields(source_consValues prefix baseRho))) /\
    source_agreeOff(source_closedHoles(((source_hiAt ctx 0)+FST q)+LENGTH args)(source_ctxNumParams ctx)(source_hiAt ctx 0))
     (source_consValues args(source_consValues(source_take(FST q)fields)reference))
     (source_consValues args(source_consValues(source_take(FST q)fields)candidate))`,

  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(source_classified_typed_execution_spec SOURCE_POS_AMBIENT_ROOT_FITTED_TELESCOPE
   ["env",`normalEnv:kenv`;"r",`source_pureKnot mode anyFuel`;"params",`initial:num->V`;"rho",`candidate:num->V`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `u:klevel`
   (X_CHOOSE_THEN `ks:source_nest_kind list`(X_CHOOSE_THEN `nds:kexpr list`(X_CHOOSE_THEN `body:kexpr`
    (X_CHOOSE_THEN `children:source_pos_tree list` STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(source_classified_typed_execution_spec SOURCE_POS_MATCHED_ROOT_CLASS_CTOR
   ["r",`source_pureKnot mode anyFuel`;"env",`genEnv:kenv`;"p",`source_passShape pass`;"ts",`children:source_pos_tree list`;
    "tbl",`source_passTable pass`;"classes",`source_passClasses pass`;"c",`source_callClass rd c`;
    "major",`source_getDefault generated(source_callClass rd c)source_defaultMajor`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REFL_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(source_nfType(source_nestCtorNf ctx [] (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)cv nds body))<=source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_passClasses pass`;`source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass)`;
     `source_pureKnot mode anyFuel`;`genEnv:kenv`;`source_passShape pass`;`tys:kexpr list`;`source_passTable pass`;
     `generated:source_target_major list`]SOURCE_CLASSES_NFS_NORMALS_RANGE) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
    MP_TAC(SPECL[`generated:source_target_major list`;`source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass)`]SOURCE_DEFAULT_CLASS_NORMALS_RANGE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(MP_TAC o SPEC `source_callClass rd c`)] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ASSUME `MEM(source_nestCtorNf ctx [] (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)cv nds body)
     (FILTER(\e. source_nfCtor e=cv_name cv)(source_majorNfs(source_getDefault generated(source_callClass rd c)source_defaultMajor)))`) THEN
    REWRITE_TAC[MEM_FILTER] THEN SIMP_TAC[];ALL_TAC] THEN
  MP_TAC(source_classified_typed_execution_spec SOURCE_ANYFUEL_FITTED_CLASSIFIED_PAYLOAD
   ["prog",`[]:source_nest_hole list`;"hi",`source_hiAt ctx 0`;"keyUs",`MAP LParam(source_ctxLps ctx)`;
    "keyArgs",`source_ctxParams ctx`;"roots",`children:source_pos_tree list`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
   REWRITE_TAC[LENGTH;SOURCE_NEST_STACK_CLOSED;SOURCE_NEST_STACK_RANGE;ALL];ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `rest:kexpr`(X_CHOOSE_THEN `ws:kexpr list`
    (X_CHOOSE_THEN `q:num#num#num`(X_CHOOSE_THEN `args:V list`(X_CHOOSE_THEN `vs:kexpr list`
     (X_CHOOSE_THEN `indices:kexpr list`(X_CHOOSE_THEN `result:kexpr`(X_CHOOSE_THEN `name:kname`
      (X_CHOOSE_THEN `nd:kexpr`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `leaf:kexpr`
       (X_CHOOSE_THEN `tele:kexpr list`(X_CHOOSE_THEN `leafR:kexpr`(X_CHOOSE_THEN `es:kexpr list`
        (X_CHOOSE_THEN `field:kexpr` STRIP_ASSUME_TAC))))))))))))))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LENGTH]) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`nds:kexpr list`;`fvs:kexpr list`;`rest:kexpr`;`ws:kexpr list`;`q:num#num#num`;`args:V list`;`vs:kexpr list`;
   `indices:kexpr list`;`result:kexpr`;`name:kname`;`nd:kexpr`;`raw:kexpr`;`leaf:kexpr`;`tele:kexpr list`;
   `leafR:kexpr`;`es:kexpr list`;`field:kexpr`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC SOURCE_POS_FIELD_LEAF_PARENT THEN EXISTS_TAC `children:source_pos_tree list` THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_anyfuel_fitted_ambient_root_classified_payload_theorems=[
 "SOURCE_ANYFUEL_FITTED_AMBIENT_ROOT_CLASSIFIED_PAYLOAD",SOURCE_ANYFUEL_FITTED_AMBIENT_ROOT_CLASSIFIED_PAYLOAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_fitted_ambient_root_classified_payload_theorems;;
