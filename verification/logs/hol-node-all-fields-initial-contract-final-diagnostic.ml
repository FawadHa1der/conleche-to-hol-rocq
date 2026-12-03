(* Every actual nonroot constructor predecessor uses its executed leaf.
   Callee metadata and extended frames are derived internally before the
   arbitrary-admissible own/inherited/deeper leaf dispatch. *)
open Con_leche;;
open Source_fitted_node_classified_payload;;
open Source_positivity_ambient_nonroot_field_predecessor;;
open Source_fitted_executed_callee_metadata;;
open Source_former_parameters;;
open Source_positivity_descendant_key_frame;;
open Source_positivity_readback_context;;
open Source_member_holes;;
let source_fitted_node_fields_spec th bindings =
 ISPECL(List.map(fun v->try List.assoc(fst(dest_var v))bindings with Not_found->v)
  (fst(strip_forall(concl th))))th;;
let source_fitted_node_fields_trace label tac goal =
 try tac goal with Failure msg ->
 Printf.printf "[NODE FIELDS MISSING %s]\n%!" label;
 print_term(snd goal);print_newline();flush stdout;failwith msg;;
let SOURCE_FITTED_NODE_ALL_FIELDS_PREDECESSOR = prove
 (`!S cval normalEnv phi baseRho g rd prefix callerClass j fields pred recOf recLevels rhs x next genEnv declarations oldCalls pins fe mode inputShape isRec pass native cv nf ctx stack hi nodeCandidate nodeReference D base node sigma X cs callerMember fs callerIdx forest rootPhi blocks current rows initial G initialBase delta priorval holes b np recK stream gens.
   source_retainedNames cval normalEnv next genEnv /\
   normalEnv=source_flattenEnv(source_passEnv pass) /\
   rd=source_passReading pass /\
   source_checkFullFold oldCalls pins source_fullEmpty declarations=INR fe /\
   source_checkBlockPass(source_core mode)fe inputShape isRec=INR pass /\
   source_natCertified S native normalEnv /\
   source_wfCertified S native normalEnv /\
   source_classesNfs(source_core mode)genEnv(source_passShape pass)(MAP cv_type(source_passFormers pass))(source_passTable pass)(source_passClasses pass)=INR (source_genClasses g) /\
   MEM (cv,nf)(source_majorCtors(source_getDefault (source_genClasses g)(source_callClass rd callerClass)source_defaultMajor)) /\
   source_classCtorOf(source_core mode)genEnv(source_passShape pass)(MAP cv_type(source_passFormers pass)) rd (source_genClasses g)(source_callClass rd callerClass)(cv,nf)=INR x /\
   SetTheory S /\
   source_callCtor g rd callerClass j=x /\
   source_classGenRule g recOf recLevels(source_callClass rd callerClass)x=SOME rhs /\
   LENGTH(fields:V list)=source_ctorNumFields x /\
   st_mem S pred(source_fittedClassPredecessors S (LENGTH(source_readClasses rd)) (source_storedClassData(APPEND blocks[current])g rd) (source_storedClassLevels(APPEND blocks[current])g rd phi) (source_storedClassParams S cval normalEnv phi baseRho prefix g rd) (source_storedClassMember(APPEND blocks[current])g rd)
    (source_generatedCall S next genEnv phi (source_classPoint S(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassMember(APPEND blocks[current])g rd)) baseRho(source_callData g rd)prefix)(callerClass,(j,fields))) /\
   source_callsSound S cval normalEnv phi(source_core mode) /\
   source_whnfFrames(source_core mode)normalEnv /\
   source_fvarRange(source_ctorWalked x)<=source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass) /\
   (!t. LENGTH(source_majorOpeners(source_getDefault (source_genClasses g) t source_defaultMajor))<=
    source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass)) /\
   source_nestStackClosed stack /\
   source_nestStackRange ctx stack /\
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   source_ctxNumParams ctx<=LENGTH(source_genPrefix g) /\
   source_memberNames(source_passShape pass)=source_ctxNames ctx /\
   nodeReference=source_readbackFrame S cval normalEnv phi(source_nestHoleImg ctx stack)hi
    (LENGTH(source_genPrefix g))(source_consValues prefix baseRho) /\
   source_agreeOff(source_closedHoles hi(source_ctxNumParams ctx)hi)nodeReference nodeCandidate /\
   GradedEnvModel S normalEnv cval /\
   source_envScoped normalEnv /\
   source_lfpFormerRecord S D normalEnv cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval normalEnv /\
   source_ctxFind ctx=Env_find normalEnv /\
   LENGTH base=source_hiAt ctx 0 /\
   (!name. MEM name(MAP FST(source_posGroup node)) <=> MEM name(source_lfpNames D)) /\
   source_posNodeFrame (source_core mode) normalEnv ctx node /\
   source_posInstNode ctx node /\
   source_lfpKeyContextAt S D normalEnv cval phi(source_keyLevels(source_posKey node))(source_keyArgs(source_posKey node))(source_hiAt ctx(LENGTH(source_posAnc node)))
    (source_posStackVariables ctx(source_posAnc node)base)sigma /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node))))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node)))(source_groupKeyFrame S cval normalEnv phi(source_hiAt ctx(LENGTH(source_posAnc node)))(source_keyArgs(source_posKey node))sigma))X /\
   source_nestGroupCtors ctx(LENGTH(source_keyArgs(source_posKey node)))(MAP FST(source_posGroup node))=INR cs /\
   MEM(cv,nf)cs /\
   source_lfpCtorDomain S D callerMember j cv nf /\
   source_lfpCtorRawSyntax cv /\
   source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\
   source_lfpCtorReturnGuard D callerMember cv nf /\
   source_lfpCtorResult D callerMember j cv nf /\
   source_nameNodup(source_lfpNames D) /\
   LENGTH(source_keyLevels(source_posKey node))=LENGTH(source_lfpLparams D) /\
   source_nthOption(source_lfpFields D callerMember)j=SOME fs /\
   source_lfpFit S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node)))(source_groupKeyFrame S cval normalEnv phi(source_hiAt ctx(LENGTH(source_posAnc node)))(source_keyArgs(source_posKey node))sigma)X callerMember callerIdx j fields /\
   source_posTreeRecords(source_core mode)normalEnv ctx(source_passTable pass)forest /\
   MEM node(source_posForest forest) /\
   MEM(source_getDefault (source_genClasses g)(source_callClass rd callerClass)source_defaultMajor)(source_genClasses g) /\
   source_targetClassMatch(source_core mode)genEnv(source_passShape pass)(MAP cv_type(source_passFormers pass))
    (source_majorOpeners(source_getDefault (source_genClasses g)(source_callClass rd callerClass)source_defaultMajor))
    (source_majorLevels(source_getDefault (source_genClasses g)(source_callClass rd callerClass)source_defaultMajor))
    (source_majorArgs(source_getDefault (source_genClasses g)(source_callClass rd callerClass)source_defaultMajor))
    (source_keyLevels(source_posKey node))
    (MAP(source_replaceFVars(source_nestHoleImg ctx(source_posAnc node)))(source_keyArgs(source_posKey node)))=INR T /\
   ALL(\e. source_fvarRange(source_nfType e)<=source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass))(source_passTable pass) /\
   stack=source_posGroupStack ctx(source_posAnc node)(source_keyLevels(source_posKey node))(source_keyArgs(source_posKey node))(source_posGroup node) /\
   hi=source_hiAt ctx(LENGTH(source_posAnc node))+LENGTH(source_posGroup node) /\
   nodeCandidate=source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node)))
    (source_groupKeyFrame S cval normalEnv phi(source_hiAt ctx(LENGTH(source_posAnc node)))(source_keyArgs(source_posKey node))sigma)X(source_posGroup node))sigma /\
   source_blockNestCtx (source_passShape pass) (source_passFormers pass)(Env_find normalEnv)=INR(ctx,holes) /\
   ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)(source_passFormers pass) /\
   source_ctxNames ctx=source_memberNames (source_passShape pass) /\
   source_lfpLparams current=source_blockLps (source_passShape pass) /\
   LENGTH(source_lfpParams current)=source_bs_nP (source_passShape pass) /\
   rootPhi=Level_substFn phi(source_blockLps (source_passShape pass))(MAP LParam(source_blockLps (source_passShape pass))) /\
   initial=source_consValues(MAP(\a. interp S cval normalEnv(source_readAt(LENGTH(source_genPrefix g))a)phi
     (source_consValues prefix baseRho))(source_ctxParams ctx))initialBase /\
   source_lfpFormerRecords S (source_flattenEnv fe) priorval blocks /\
   ALL(\name. Env_find (source_flattenEnv fe) name=NONE)(source_ctxNames ctx) /\
   GradedTransfer S cval normalEnv next genEnv /\
   GradedEnvModel S genEnv next /\
   source_callsSound S next genEnv phi(source_core mode) /\
   ALL(\cv. cv_lparams cv=source_blockLps (source_passShape pass) /\ source_closedWithParams(source_blockLps (source_passShape pass))(cv_type cv) /\
    ?caps. Env_find genEnv(cv_name cv)=SOME(CIIndAll cv caps))(source_passFormers pass) /\
   ALL(source_resolved normalEnv)(source_ctxNames ctx) /\
   ALL(source_constsResolve normalEnv)(source_ctxParams ctx) /\
   source_posForestSupport normalEnv ctx forest /\
   source_bs_nP (source_passShape pass)=LENGTH (source_ctxParams ctx) /\
   source_checkBlockClasses(source_core mode)normalEnv (source_passShape pass) (source_ctxParams ctx) (source_passCtors pass)=INR(rd,(source_passClasses pass)) /\
   LENGTH(source_genPrefix g)=LENGTH (source_ctxParams ctx)+delta /\
   GSat S cval normalEnv(source_variableContext (source_ctxParams ctx))phi(source_dropFrame delta(source_consValues prefix baseRho)) /\
   (!k. source_callsSound S cval normalEnv phi(source_pureKnot mode k)) /\
   source_lfpFormerRecords S normalEnv cval(APPEND blocks[current]) /\
   source_lfpStoredRecords S normalEnv cval blocks /\
   source_posExpansionScope normalEnv blocks(source_ctxNames ctx) /\
   source_lfpCtorReturnGuardCoverage normalEnv blocks /\
   source_lfpConstructorCoverage S normalEnv blocks /\
   source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage normalEnv cval blocks /\
   source_lfpCtorSyntaxCoverage normalEnv blocks /\
   source_lfpCtorResultCoverage normalEnv blocks /\
   source_lfpNames current=source_ctxNames ctx /\
   source_posBoundCertifiedForest(source_core mode)normalEnv ctx (source_passTable pass) base forest /\
   ALL(source_posLeafKey ctx)(source_posForest forest) /\
   rows=source_posAnnotateForest forest 1 0 /\
   source_lfpTableShape current /\
   source_lfpWidth current=source_lfpMembers current /\
   source_posReadback S cval normalEnv phi ctx[](LENGTH(source_genPrefix g)) (source_consValues prefix baseRho)=
    source_lfpFrame S current rootPhi initial(source_lfpCarrier S current rootPhi initial) /\
   base=APPEND(source_ctxParams ctx)holes /\
   source_boundVariables base /\
   source_retainedNames(source_lfpFrozenValues current)(source_lfpFrozenEnv current)cval normalEnv /\
   1<=b /\
   b<1+LENGTH(source_posForest forest) /\
   node=source_posIndexedNode rows b /\
   D=source_posDatum blocks current rows b /\
   (Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node)))=source_posLevels blocks current rows phi b /\
   source_posAmbientAdmissibleValues S cval normalEnv phi rootPhi ctx base blocks current rows initial (LENGTH(source_genPrefix g)) (source_consValues prefix baseRho) b G sigma /\
   GSat S cval normalEnv(source_variableContext base)phi(source_posReadback S cval normalEnv phi ctx[](LENGTH(source_genPrefix g)) (source_consValues prefix baseRho)) /\
   source_boundVariables (source_ctxParams ctx) /\
   source_memberNames (source_passShape pass)=MAP cv_name (source_passFormers pass) /\
   ALL(\cv. cv_lparams cv=source_blockLps (source_passShape pass) /\ source_closedWithParams(source_blockLps (source_passShape pass))(cv_type cv) /\
     ?caps. Env_find normalEnv(cv_name cv)=SOME(CIIndAll cv caps))(source_passFormers pass) /\
   source_generationReady g /\
   ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   source_ctxNumParams ctx<=(LENGTH(source_genPrefix g)) /\
   source_passParams pass=source_ctxParams ctx /\
   genEnv=source_consBlockCtors np(source_passCtors pass)(source_flattenEnv(source_passEnv pass)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval blocks /\
   source_lfpContainerSupportedState S genEnv next(APPEND blocks[current]) /\
   source_lfpShapeCoverage(APPEND blocks[current]) /\
   source_resultMapM(source_classFormerTy genEnv(source_passFormers pass))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_classRecTysOk(source_core mode)genEnv g recK(source_bs_recs(source_passShape pass))stream(source_readClasses rd)=INR gens /\
   recOf=source_classRecOf(source_readClasses rd)gens ==>
   ?owner calleeMember calleeIdx calleeValue.
    owner<1+LENGTH(source_posForest forest) /\
    calleeMember<source_lfpWidth(source_posDatum blocks current rows owner) /\
    st_mem S calleeIdx(source_lfpIndexSpace S(source_posDatum blocks current rows owner)
     (source_posAmbientLevels blocks current rows phi rootPhi owner)
     (source_posTrueFrame S cval normalEnv phi ctx rows initial (LENGTH(source_genPrefix g)) (source_consValues prefix baseRho) owner)calleeMember) /\
    source_posAmbientCheckedClassTag S cval normalEnv phi rootPhi ctx blocks current rows initial (LENGTH(source_genPrefix g)) (source_consValues prefix baseRho)
     (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
     (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval normalEnv phi baseRho prefix g rd)
     (source_storedClassMember(APPEND blocks[current])g rd)(source_core mode)genEnv (source_passShape pass)(MAP cv_type (source_passFormers pass))
     (source_storedClassMajor g rd)owner calleeMember calleeIdx calleeValue pred /\
    ((owner=b /\ st_mem S calleeValue(st_app S(X calleeMember)calleeIdx)) \/ G owner calleeMember calleeIdx calleeValue \/
     (source_posDepth forest rows b<source_posDepth forest rows owner /\
      ?frame. source_posAmbientNodeAdmissible S cval normalEnv phi rootPhi ctx base blocks current rows initial (LENGTH(source_genPrefix g)) (source_consValues prefix baseRho) owner
       (c_nestAddOwn(st_core S)G b(source_lfpWidth D)
        (source_lfpIndexSpace S D (Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node)))(source_posTrueFrame S cval normalEnv phi ctx rows initial (LENGTH(source_genPrefix g)) (source_consValues prefix baseRho) b))X)frame /\
      st_mem S calleeValue(st_app S(source_lfpCarrier S(source_posDatum blocks current rows owner)
       (source_posAmbientLevels blocks current rows phi rootPhi owner)frame calleeMember)calleeIdx)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(source_fitted_node_fields_spec SOURCE_FITTED_NODE_CLASSIFIED_PAYLOAD
   ["count",`(LENGTH(source_readClasses rd))`;
    "data",`(source_storedClassData(APPEND blocks[current])g rd)`;
    "levels",`(source_storedClassLevels(APPEND blocks[current])g rd phi)`;
    "graphParams",`(source_storedClassParams S cval normalEnv phi baseRho prefix g rd)`;
    "member",`(source_storedClassMember(APPEND blocks[current])g rd)`;
    "tup",`(source_classPoint S(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassMember(APPEND blocks[current])g rd))`;
    "generated",`(source_genClasses g)`;
    "tys",`(MAP cv_type(source_passFormers pass))`;
    "c",`callerClass:num`;
    "m",`callerMember:num`;
    "idx",`callerIdx:V`;
    "candidate",`nodeCandidate:num->V`;
    "reference",`nodeReference:num->V`;
    "prog",`stack:source_nest_hole list`;"rho",`sigma:num->V`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_fitted_node_fields_trace "payload" (FIRST_ASSUM ACCEPT_TAC);
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC))] THEN
  SUBGOAL_THEN `LENGTH(source_take(FST(q:num#num#num))(fields:V list))=FST q` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_TAKE_LENGTH_EQ THEN
    MP_TAC(ASSUME `FST(q:num#num#num)<LENGTH(fields:V list)`) THEN MESON_TAC[LT_IMP_LE];ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(stack:source_nest_hole list))=hi` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `stack=source_posGroupStack ctx(source_posAnc node)(source_keyLevels(source_posKey node))(source_keyArgs(source_posKey node))(source_posGroup node)`;
     SOURCE_POS_GROUP_STACK_HI;GSYM(ASSUME `hi=source_hiAt ctx(LENGTH(source_posAnc node))+LENGTH(source_posGroup node)`)];ALL_TAC] THEN
  SUBGOAL_THEN `hi<=hi+FST(q:num#num#num)` ASSUME_TAC THENL
   [REWRITE_TAC[LE_ADD];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpNames current=source_memberNames(source_passShape pass)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `source_lfpNames current=source_ctxNames ctx`;
     ASSUME `source_ctxNames ctx=source_memberNames(source_passShape pass)`];ALL_TAC] THEN
  MP_TAC(source_fitted_node_fields_spec SOURCE_FITTED_EXECUTED_CALLEE_METADATA
   ["tys",`MAP cv_type(source_passFormers pass)`;
    "targetClass",`FST(SND(q:num#num#num))`;"c",`source_callRecursor rd(FST(SND(q:num#num#num)))`;
    "major",`source_getDefault(source_genClasses g)(FST(SND(q:num#num#num)))source_defaultMajor`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_fitted_node_fields_trace "metadata" (FIRST[FIRST_ASSUM ACCEPT_TAC;REFL_TAC;
   REWRITE_TAC[GSYM(ASSUME `recOf=source_classRecOf(source_readClasses rd)gens`)] THEN FIRST_ASSUM ACCEPT_TAC]);
   REWRITE_TAC[ASSUME `source_passParams pass=source_ctxParams ctx`] THEN
   DISCH_THEN(fun th->MAP_EVERY ASSUME_TAC(CONJUNCTS th))] THEN
  SUBGOAL_THEN `GSat S cval normalEnv(source_variableContext(source_ctxParams ctx))phi
   (source_dropFrame(delta+LENGTH(APPEND(fields:V list)args))
    (source_consValues(APPEND fields args)(source_consValues prefix baseRho)))` ASSUME_TAC THENL
   [REWRITE_TAC[SPECL[`APPEND(fields:V list)args`;`delta:num`;`source_consValues prefix baseRho`]SOURCE_DROP_FRAME_ADDED_PREFIX] THEN
    source_fitted_node_fields_trace "frame" (FIRST_ASSUM ACCEPT_TAC);ALL_TAC] THEN
  (fun goal ->
   let findeq lhs = List.find(fun th->try aconv(fst(dest_eq(concl th)))lhs with Failure _->false)(List.map snd(fst goal)) in
   let norm=[GSYM(findeq `LENGTH(fields:V list)`);findeq `LENGTH(vs:kexpr list)`;
    findeq `LENGTH(tele:kexpr list)`;findeq `LENGTH(source_take(FST(q:num#num#num))(fields:V list))`;
    SOURCE_CONS_VALUES_APPEND;LENGTH_APPEND;LENGTH;ADD_ASSOC;findeq `source_hiAt ctx(LENGTH(stack:source_nest_hole list))`] in
   (RULE_ASSUM_TAC(REWRITE_RULE norm) THEN
    (fun goal ->
     let predth=List.find(fun th->try aconv(fst(dest_eq(concl th)))`pred:V` with Failure _->false)(List.map snd(fst goal)) in
     let th=REWRITE_RULE norm(source_fitted_node_fields_spec SOURCE_POS_AMBIENT_NONROOT_FIELD_PREDECESSOR
   ["evalEnv",`normalEnv:kenv`;
    "roots",`forest:source_pos_tree list`;
    "tbl",`(source_passTable pass)`;
    "p",`(source_passShape pass)`;
    "cvs",`(source_passFormers pass)`;
    "pfvs",`(source_ctxParams ctx)`;
    "classRead",`rd:source_class_read`;
    "checkedCtors",`(source_passCtors pass)`;
    "checkedMajors",`(source_passClasses pass)`;
    "checkedTable",`(source_passTable pass)`;
    "priorEnv",`(source_flattenEnv fe)`;
    "priorVal",`priorval:kname->(kname->num)->V`;
    "dt",`(LENGTH(source_genPrefix g))`;
    "target",`(source_consValues prefix baseRho)`;
    "rho",`nodeCandidate:num->V`;
    "t",`node:source_pos_tree`;
    "prog",`source_posAnc node`;
    "parentUs",`source_keyLevels(source_posKey node)`;
    "ds",`source_keyArgs(source_posKey node)`;
    "grp",`source_posGroup node`;
    "psi",`Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node))`;
    "params",`source_groupKeyFrame S cval normalEnv phi(source_hiAt ctx(LENGTH(source_posAnc node)))(source_keyArgs(source_posKey node))sigma`;
    "ys",`APPEND(source_take(FST(q:num#num#num))(fields:V list))args`;
    "candidate",`source_consValues(APPEND(source_take(FST(q:num#num#num))(fields:V list))args)nodeCandidate`;
    "hi",`hi:num`;
    "m",`source_storedClassMember(APPEND blocks[current])g rd(source_callRecursor rd(FST(SND(q:num#num#num))))`;
    "value",`spine_apps S(EL(FST(q:num#num#num))fields)args`;
    "d",`hi+FST(q:num#num#num)`;
    "nf",`nd:kexpr`;
    "f",`source_fieldOpenImages(source_nestHoleImg ctx(stack:source_nest_hole list))(hi)(LENGTH(source_genPrefix g))`;
    "openDepth",`LENGTH(source_genPrefix g)+LENGTH(fields:V list)`;
    "majDom",`leafR:kexpr`;
    "walked",`source_getDefault(ws:kexpr list)(FST(q:num#num#num))(EBVar 0)`;
    "openedVars",`vs:kexpr list`;
    "extra",`delta+LENGTH(APPEND(fields:V list)args)`;
    "c",`source_callRecursor rd(FST(SND(q:num#num#num)))`;
    "major",`source_getDefault(source_genClasses g)(FST(SND(q:num#num#num)))source_defaultMajor`;
    "targetClass",`FST(SND(q:num#num#num))`;
    "actualDepth",`LENGTH(source_genPrefix g)+LENGTH(APPEND(fields:V list)args)`;
    "callFrame",`source_consValues(APPEND(fields:V list)args)(source_consValues prefix baseRho)`;
    "generatedValues",`APPEND(fields:V list)args`;
    "indexReference",`source_consValues(args:V list)(source_consValues(source_take(FST(q:num#num#num))fields)nodeReference)`;
    "idx",`source_classPoint S(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassMember(APPEND blocks[current])g rd)(source_callRecursor rd(FST(SND(q:num#num#num))))(MAP(\a. interp S cval normalEnv(source_readAt(LENGTH(source_genPrefix g)+LENGTH(APPEND(fields:V list)args))a)phi(source_consValues(APPEND(fields:V list)args)(source_consValues prefix baseRho)))indices)`]) in
     (MP_TAC th THEN ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN source_fitted_node_fields_trace "endpoint" (FIRST[FIRST_ASSUM ACCEPT_TAC;REFL_TAC;
        REWRITE_TAC[GSYM predth] THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[ASSUME `LENGTH(source_genPrefix g)=LENGTH(source_ctxParams ctx)+delta`;ADD_ASSOC] THEN REFL_TAC]);
       REWRITE_TAC[GSYM predth] THEN DISCH_THEN(X_CHOOSE_THEN `owner:num` (fun th->MAP_EVERY ASSUME_TAC(CONJUNCTS th)))] THEN
      MAP_EVERY EXISTS_TAC[`owner:num`;`source_storedClassMember(APPEND blocks[current])g rd(source_callRecursor rd(FST(SND(q:num#num#num))))`;`source_classPoint S(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassMember(APPEND blocks[current])g rd)(source_callRecursor rd(FST(SND(q:num#num#num))))(MAP(\a. interp S cval normalEnv(source_readAt(LENGTH(source_genPrefix g)+LENGTH(APPEND(fields:V list)args))a)phi(source_consValues(APPEND(fields:V list)args)(source_consValues prefix baseRho)))indices)`;`spine_apps S(EL(FST(q:num#num#num))fields)args`] THEN
      REWRITE_TAC norm THEN REPEAT CONJ_TAC THEN source_fitted_node_fields_trace "result" (FIRST_ASSUM ACCEPT_TAC))goal))goal)
);;
let source_fitted_node_all_fields_predecessor_theorems=["SOURCE_FITTED_NODE_ALL_FIELDS_PREDECESSOR",SOURCE_FITTED_NODE_ALL_FIELDS_PREDECESSOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED NODE ALL FIELDS PREDECESSOR VERIFIED] %s\n%!" name)source_fitted_node_all_fields_predecessor_theorems;;
