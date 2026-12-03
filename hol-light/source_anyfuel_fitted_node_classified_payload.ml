(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_fitted_classified_payload;;
open Source_anyfuel_prefix;;
open Source_class_normal_range;;
open Source_positivity_classified_typed_execution;;
open Source_positivity_ctor_execution;;
open Source_positivity_generated_class_ctor;;
open Source_positivity_node_fitted_telescope;;
open Source_positivity_readback_context;;
open Source_positivity_stack_variables;;

let SOURCE_ANYFUEL_FITTED_NODE_CLASSIFIED_PAYLOAD = prove
 (`!S count data levels graphParams member cval normalEnv phi tup baseRho g rd prefix c j fields pred recOf recLevels rhs x next genEnv declarations. !oldCalls:source_calls. !pins fe mode anyFuel inputShape isRec pass native tys generated cv nf ctx prog hi candidate reference D base node rho X cs m fs idx forest.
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
   source_nestStackClosed prog /\
   source_nestStackRange ctx prog /\
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   source_ctxNumParams ctx<=LENGTH(source_genPrefix g) /\
   source_memberNames(source_passShape pass)=source_ctxNames ctx /\
   reference=source_readbackFrame S cval normalEnv phi(source_nestHoleImg ctx prog)hi
    (LENGTH(source_genPrefix g))(source_consValues prefix baseRho) /\
   source_agreeOff(source_closedHoles hi(source_ctxNumParams ctx)hi)reference candidate /\
   GradedEnvModel S normalEnv cval /\
   source_envScoped normalEnv /\
   source_lfpFormerRecord S D normalEnv cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval normalEnv /\
   source_ctxFind ctx=Env_find normalEnv /\
   LENGTH base=source_hiAt ctx 0 /\
   (!name. MEM name(MAP FST(source_posGroup node)) <=> MEM name(source_lfpNames D)) /\
   source_posNodeFrame (source_pureKnot mode anyFuel) normalEnv ctx node /\
   source_posInstNode ctx node /\
   source_lfpKeyContextAt S D normalEnv cval phi(source_keyLevels(source_posKey node))(source_keyArgs(source_posKey node))(source_hiAt ctx(LENGTH(source_posAnc node)))
    (source_posStackVariables ctx(source_posAnc node)base)rho /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node))))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node)))(source_groupKeyFrame S cval normalEnv phi(source_hiAt ctx(LENGTH(source_posAnc node)))(source_keyArgs(source_posKey node))rho))X /\
   source_nestGroupCtors ctx(LENGTH(source_keyArgs(source_posKey node)))(MAP FST(source_posGroup node))=INR cs /\
   MEM(cv,nf)cs /\
   source_lfpCtorDomain S D m j cv nf /\
   source_lfpCtorRawSyntax cv /\
   source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\
   source_lfpCtorReturnGuard D m cv nf /\
   source_lfpCtorResult D m j cv nf /\
   source_nameNodup(source_lfpNames D) /\
   LENGTH(source_keyLevels(source_posKey node))=LENGTH(source_lfpLparams D) /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_lfpFit S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node)))(source_groupKeyFrame S cval normalEnv phi(source_hiAt ctx(LENGTH(source_posAnc node)))(source_keyArgs(source_posKey node))rho)X m idx j fields /\
   source_posTreeRecords(source_pureKnot mode anyFuel)normalEnv ctx(source_passTable pass)forest /\
   MEM node(source_posForest forest) /\
   MEM(source_getDefault generated(source_callClass rd c)source_defaultMajor)generated /\
   source_targetClassMatch(source_pureKnot mode anyFuel)genEnv(source_passShape pass)tys
    (source_majorOpeners(source_getDefault generated(source_callClass rd c)source_defaultMajor))
    (source_majorLevels(source_getDefault generated(source_callClass rd c)source_defaultMajor))
    (source_majorArgs(source_getDefault generated(source_callClass rd c)source_defaultMajor))
    (source_keyLevels(source_posKey node))
    (MAP(source_replaceFVars(source_nestHoleImg ctx(source_posAnc node)))(source_keyArgs(source_posKey node)))=INR T /\
   ALL(\e. source_fvarRange(source_nfType e)<=source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass))(source_passTable pass) /\
   prog=source_posGroupStack ctx(source_posAnc node)(source_keyLevels(source_posKey node))(source_keyArgs(source_posKey node))(source_posGroup node) /\
   hi=source_hiAt ctx(LENGTH(source_posAnc node))+LENGTH(source_posGroup node) /\
   candidate=source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node)))
    (source_groupKeyFrame S cval normalEnv phi(source_hiAt ctx(LENGTH(source_posAnc node)))(source_keyArgs(source_posKey node))rho)X(source_posGroup node))rho ==>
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
    source_posOpenedPath(source_pureKnot mode anyFuel)normalEnv ctx prog(hi+FST q)raw nd(SND(SND q))leaf /\
    source_posScopedPath ctx prog(hi+FST q)nd((hi+FST q)+LENGTH args)leaf /\
    source_posFieldLeaf ctx prog leaf (source_posKids node) /\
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
  MP_TAC(source_classified_typed_execution_spec SOURCE_POS_NODE_FITTED_TELESCOPE
   ["env",`normalEnv:kenv`;"t",`node:source_pos_tree`;"r",`source_pureKnot mode anyFuel`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `u:klevel`
   (X_CHOOSE_THEN `ks:source_nest_kind list`(X_CHOOSE_THEN `nds:kexpr list`(X_CHOOSE_THEN `body:kexpr`
    (X_CHOOSE_THEN `children:source_pos_tree list` STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(source_classified_typed_execution_spec SOURCE_POS_GENERATED_NODE_CLASS_CTOR
   ["r",`source_pureKnot mode anyFuel`;"env",`genEnv:kenv`;"roots",`forest:source_pos_tree list`;"u",`node:source_pos_tree`;
    "ts",`children:source_pos_tree list`;"p",`source_passShape pass`;"tbl",`source_passTable pass`;
    "classes",`source_passClasses pass`;"major",`source_getDefault generated(source_callClass rd c)source_defaultMajor`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[GSYM(ASSUME `prog=source_posGroupStack ctx(source_posAnc node)(source_keyLevels(source_posKey node))(source_keyArgs(source_posKey node))(source_posGroup node)`);
   GSYM(ASSUME `hi=source_hiAt ctx(LENGTH(source_posAnc node))+LENGTH(source_posGroup node)`)] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_fvarRange(source_nfType(source_nestCtorNf ctx prog hi(source_keyLevels(source_posKey node))(source_keyArgs(source_posKey node))cv nds body))<=source_bs_nP (source_passShape pass)+source_blockK (source_passShape pass)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`(source_passClasses pass):source_target_major list`;`source_bs_nP (source_passShape pass)+source_blockK (source_passShape pass)`;`(source_pureKnot mode anyFuel):source_calls`;`genEnv:kenv`;
     `(source_passShape pass):source_block_shape`;`tys:kexpr list`;`(source_passTable pass):source_nest_ctor_nf list`;`generated:source_target_major list`]SOURCE_CLASSES_NFS_NORMALS_RANGE) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
    MP_TAC(SPECL[`generated:source_target_major list`;`source_bs_nP (source_passShape pass)+source_blockK (source_passShape pass)`]SOURCE_DEFAULT_CLASS_NORMALS_RANGE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(MP_TAC o SPEC `(source_callClass rd c):num`)] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ASSUME `MEM(source_nestCtorNf ctx prog hi(source_keyLevels(source_posKey node))(source_keyArgs(source_posKey node))cv nds body)
     (FILTER(\e. source_nfCtor e=cv_name cv)(source_majorNfs(source_getDefault generated (source_callClass rd c) source_defaultMajor)))`) THEN
    REWRITE_TAC[MEM_FILTER] THEN SIMP_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `hi=source_hiAt ctx(LENGTH(prog:source_nest_hole list))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_POS_GROUP_STACK_HI];ALL_TAC] THEN
  MP_TAC(source_classified_typed_execution_spec SOURCE_ANYFUEL_FITTED_CLASSIFIED_PAYLOAD
   ["keyUs",`source_keyLevels(source_posKey node)`;"keyArgs",`source_keyArgs(source_posKey node)`;
    "roots",`children:source_pos_tree list`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
   REWRITE_TAC[ASSUME `prog=source_posGroupStack ctx(source_posAnc node)(source_keyLevels(source_posKey node))(source_keyArgs(source_posKey node))(source_posGroup node)`;
    ASSUME `hi=source_hiAt ctx(LENGTH(source_posAnc node))+LENGTH(source_posGroup node)`;
    ASSUME `candidate=source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node)))
      (source_groupKeyFrame S cval normalEnv phi(source_hiAt ctx(LENGTH(source_posAnc node)))(source_keyArgs(source_posKey node))rho)X(source_posGroup node))rho`] THEN
   FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `rest:kexpr`(X_CHOOSE_THEN `ws:kexpr list`
    (X_CHOOSE_THEN `q:num#num#num`(X_CHOOSE_THEN `args:V list`(X_CHOOSE_THEN `vs:kexpr list`
     (X_CHOOSE_THEN `indices:kexpr list`(X_CHOOSE_THEN `result:kexpr`(X_CHOOSE_THEN `name:kname`
      (X_CHOOSE_THEN `nd:kexpr`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `leaf:kexpr`
       (X_CHOOSE_THEN `tele:kexpr list`(X_CHOOSE_THEN `leafR:kexpr`(X_CHOOSE_THEN `es:kexpr list`
        (X_CHOOSE_THEN `field:kexpr` STRIP_ASSUME_TAC))))))))))))))))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`nds:kexpr list`;`fvs:kexpr list`;`rest:kexpr`;`ws:kexpr list`;`q:num#num#num`;`args:V list`;`vs:kexpr list`;
   `indices:kexpr list`;`result:kexpr`;`name:kname`;`nd:kexpr`;`raw:kexpr`;`leaf:kexpr`;`tele:kexpr list`;
   `leafR:kexpr`;`es:kexpr list`;`field:kexpr`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC SOURCE_POS_FIELD_LEAF_PARENT THEN EXISTS_TAC `children:source_pos_tree list` THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_anyfuel_fitted_node_classified_payload_theorems=[
 "SOURCE_ANYFUEL_FITTED_NODE_CLASSIFIED_PAYLOAD",SOURCE_ANYFUEL_FITTED_NODE_CLASSIFIED_PAYLOAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_fitted_node_classified_payload_theorems;;
