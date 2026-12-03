(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_fitted_executed_callee_metadata;;
open Source_anyfuel_fitted_pass_root_classified_payload;;
open Source_anyfuel_positivity_ambient_root_field_predecessor;;
open Source_anyfuel_prefix;;
open Source_ctor_entry_records;;
open Source_former_parameters;;
open Source_hole_spines;;
open Source_member_holes;;
open Source_pass_ambient_candidate_context;;
open Source_positivity_descendant_key_frame;;
open Source_positivity_prepared_forest;;
open Source_positivity_selected_leaf;;

let source_anyfuel_fitted_root_fields_spec th bindings =
 ISPECL(List.map(fun v->try List.assoc(fst(dest_var v))bindings with Not_found->v)
  (fst(strip_forall(concl th))))th;;

let SOURCE_ANYFUEL_FITTED_ROOT_ALL_FIELDS_PREDECESSOR = prove
 (`!S cval normalEnv phi rootPhi baseRho g rd prefix callerClass j fields pred recOf recLevels rhs x next genEnv declarations. !oldCalls:source_calls. !pins fe mode anyFuel inputShape isRec pass native cv nf ctx rowRoots rootCandidate rootReference D holes initial X callerMember callerIdx fs cs css priorval iws outs blocks forest forests rows base G initialBase delta np recK stream gens.
   source_retainedNames cval normalEnv next genEnv /\
   normalEnv=source_flattenEnv(source_passEnv pass) /\
   rd=source_passReading pass /\
   source_anyFuelPrefix declarations pins fe /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe inputShape isRec=INR pass /\
   source_natCertified S native normalEnv /\
   source_wfCertified S native normalEnv /\
   source_classesNfs(source_pureKnot mode anyFuel)genEnv(source_passShape pass)(MAP cv_type(source_passFormers pass))(source_passTable pass)(source_passClasses pass)=INR (source_genClasses g) /\
   MEM (cv,nf)(source_majorCtors(source_getDefault (source_genClasses g)(source_callClass rd callerClass)source_defaultMajor)) /\
   source_classCtorOf(source_pureKnot mode anyFuel)genEnv(source_passShape pass)(MAP cv_type(source_passFormers pass)) rd (source_genClasses g)(source_callClass rd callerClass)(cv,nf)=INR x /\
   SetTheory S /\
   source_callCtor g rd callerClass j=x /\
   source_classGenRule g recOf recLevels(source_callClass rd callerClass)x=SOME rhs /\
   LENGTH(fields:V list)=source_ctorNumFields x /\
   st_mem S pred(source_fittedClassPredecessors S (LENGTH(source_readClasses rd)) (source_storedClassData(APPEND blocks[D])g rd) (source_storedClassLevels(APPEND blocks[D])g rd phi) (source_storedClassParams S cval normalEnv phi baseRho prefix g rd) (source_storedClassMember(APPEND blocks[D])g rd)
    (source_generatedCall S next genEnv phi (source_classPoint S(source_storedClassData(APPEND blocks[D])g rd)(source_storedClassLevels(APPEND blocks[D])g rd phi)(source_storedClassMember(APPEND blocks[D])g rd)) baseRho(source_callData g rd)prefix)(callerClass,(j,fields))) /\
   source_callsSound S cval normalEnv phi(source_pureKnot mode anyFuel) /\
   source_whnfFrames(source_pureKnot mode anyFuel)normalEnv /\
   source_fvarRange(source_ctorWalked x)<=source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass) /\
   (!t. LENGTH(source_majorOpeners(source_getDefault (source_genClasses g) t source_defaultMajor))<=
    source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass)) /\
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   source_ctxNumParams ctx<=LENGTH(source_genPrefix g) /\
   source_memberNames(source_passShape pass)=source_ctxNames ctx /\
   rootReference=source_readbackFrame S cval normalEnv phi(source_nestHoleImg ctx ([]:source_nest_hole list))(source_hiAt ctx 0)
    (LENGTH(source_genPrefix g))(source_consValues prefix baseRho) /\
   source_agreeOff(source_closedHoles (source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0))rootReference rootCandidate /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval normalEnv /\
   source_lfpCtorDomain S D callerMember j cv nf /\
   source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\
   source_nameNodup(source_lfpLparams D) /\
   LENGTH(source_lfpLparams D)=LENGTH(cv_lparams cv) /\
   source_lfpNames D=source_ctxNames ctx /\
   source_lfpLparams D=source_ctxLps ctx /\
   LENGTH(source_lfpParams D)=LENGTH(source_ctxParams ctx) /\
   rootPhi=Level_substFn phi(source_lfpLparams D)(MAP LParam(source_lfpLparams D)) /\
   source_lfpParamSat S D rootPhi initial /\
   c_inTupleSpace(st_core S)(source_lfpLevel D rootPhi)(source_lfpWidth D)(source_lfpIndexSpace S D rootPhi initial)X /\
   source_ctxNames ctx=source_memberNames (source_passShape pass) /\
   callerMember<LENGTH(source_ctxNames ctx) /\
   source_nthOption(source_ms_ctors(source_blockMemberAt (source_passShape pass) callerMember))j=SOME(cv,nf) /\
   source_nthOption(source_lfpFields D callerMember)j=SOME fs /\
   source_posDeriv (source_pureKnot mode anyFuel) normalEnv ctx(SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))
    (source_ctxParams ctx)(source_ctxNames ctx)holes cs)rowRoots /\
   MEM(cv,nf)cs /\
   source_lfpCtorRawSyntax cv /\
   LENGTH(source_ctxNames ctx)=LENGTH(holes:kexpr list) /\
   source_hiAt ctx 0=LENGTH(APPEND(source_ctxParams ctx)holes) /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   rootCandidate=source_lfpFrame S D rootPhi initial X /\
   GradedEnvModel S(source_flattenEnv fe)priorval /\
   (!psi. source_callsSound S priorval(source_flattenEnv fe)psi(source_pureKnot mode anyFuel)) /\
   source_blockLevelParams inputShape /\
   source_nameNodup(source_memberNames inputShape) /\
   source_blockNestCtx(source_passShape pass)(source_passFormers pass)(Env_find normalEnv)=INR(ctx,holes) /\
   cval=source_recordedFormerReadings S priorval(source_flattenEnv fe)ctx iws
    (source_passShape pass)outs(source_passFormers pass) /\
   D=source_recordedLfpData S priorval(source_flattenEnv fe)ctx iws(source_passShape pass)outs /\
   source_lfpFit S D rootPhi initial X callerMember callerIdx j fields /\
   source_posRootRecords(source_pureKnot mode anyFuel)normalEnv ctx holes css(source_passTable pass) /\
   MEM cs css /\
   MEM(source_getDefault (source_genClasses g)(source_callClass rd callerClass)source_defaultMajor)(source_genClasses g) /\
   source_targetClassMatch(source_pureKnot mode anyFuel)genEnv(source_passShape pass)(MAP cv_type(source_passFormers pass))
    (source_majorOpeners(source_getDefault (source_genClasses g)(source_callClass rd callerClass)source_defaultMajor))
    (source_majorLevels(source_getDefault (source_genClasses g)(source_callClass rd callerClass)source_defaultMajor))
    (source_majorArgs(source_getDefault (source_genClasses g)(source_callClass rd callerClass)source_defaultMajor))
    (MAP LParam(source_ctxLps ctx))(MAP(source_replaceFVars(source_nestHoleImg ctx []))(source_ctxParams ctx))=INR T /\
   ALL(\e. source_fvarRange(source_nfType e)<=source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass))(source_passTable pass) /\
   ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)(source_passFormers pass) /\
   source_lfpLparams D=source_blockLps (source_passShape pass) /\
   LENGTH(source_lfpParams D)=source_bs_nP (source_passShape pass) /\
   rootPhi=Level_substFn phi(source_blockLps (source_passShape pass))(MAP LParam(source_blockLps (source_passShape pass))) /\
   initial=source_consValues(MAP(\a. interp S cval normalEnv(source_readAt(LENGTH(source_genPrefix g))a)phi
     (source_consValues prefix baseRho))(source_ctxParams ctx))initialBase /\
   source_lfpFormerRecords S (source_flattenEnv fe) priorval blocks /\
   ALL(\name. Env_find (source_flattenEnv fe) name=NONE)(source_ctxNames ctx) /\
   GradedTransfer S cval normalEnv next genEnv /\
   GradedEnvModel S genEnv next /\
   source_callsSound S next genEnv phi(source_pureKnot mode anyFuel) /\
   ALL(\cv. cv_lparams cv=source_blockLps (source_passShape pass) /\ source_closedWithParams(source_blockLps (source_passShape pass))(cv_type cv) /\
    ?caps. Env_find genEnv(cv_name cv)=SOME(CIIndAll cv caps))(source_passFormers pass) /\
   ALL(source_resolved normalEnv)(source_ctxNames ctx) /\
   ALL(source_constsResolve normalEnv)(source_ctxParams ctx) /\
   source_posForestSupport normalEnv ctx forest /\
   source_bs_nP (source_passShape pass)=LENGTH (source_ctxParams ctx) /\
   source_checkBlockClasses(source_pureKnot mode anyFuel)normalEnv (source_passShape pass) (source_ctxParams ctx) (source_passCtors pass)=INR(rd,(source_passClasses pass)) /\
   LENGTH(source_genPrefix g)=LENGTH (source_ctxParams ctx)+delta /\
   GSat S cval normalEnv(source_variableContext (source_ctxParams ctx))phi(source_dropFrame delta(source_consValues prefix baseRho)) /\
   GradedEnvModel S normalEnv cval /\
   source_envScoped normalEnv /\
   (!k. source_callsSound S cval normalEnv phi(source_pureKnot mode k)) /\
   source_lfpFormerRecords S normalEnv cval(APPEND blocks[D]) /\
   source_lfpStoredRecords S normalEnv cval blocks /\
   source_posExpansionScope normalEnv blocks(source_ctxNames ctx) /\
   source_lfpCtorReturnGuardCoverage normalEnv blocks /\
   source_lfpConstructorCoverage S normalEnv blocks /\
   source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage normalEnv cval blocks /\
   source_lfpCtorSyntaxCoverage normalEnv blocks /\
   source_lfpCtorResultCoverage normalEnv blocks /\
   source_ctxFind ctx=Env_find normalEnv /\
   LENGTH base=source_hiAt ctx 0 /\
   source_posBoundCertifiedForest(source_pureKnot mode anyFuel)normalEnv ctx (source_passTable pass) base forest /\
   ALL(source_posLeafKey ctx)(source_posForest forest) /\
   rows=source_posAnnotateForest forest 1 0 /\
   source_lfpTableShape D /\
   source_lfpWidth D=source_lfpMembers D /\
   source_posReadback S cval normalEnv phi ctx[](LENGTH(source_genPrefix g)) (source_consValues prefix baseRho)=
    source_lfpFrame S D rootPhi initial(source_lfpCarrier S D rootPhi initial) /\
   GSat S cval normalEnv(source_variableContext base)phi(source_posReadback S cval normalEnv phi ctx[](LENGTH(source_genPrefix g)) (source_consValues prefix baseRho)) /\
   source_boundVariables (source_ctxParams ctx) /\
   source_memberNames (source_passShape pass)=MAP cv_name (source_passFormers pass) /\
   ALL(\cv. cv_lparams cv=source_blockLps (source_passShape pass) /\ source_closedWithParams(source_blockLps (source_passShape pass))(cv_type cv) /\
     ?caps. Env_find normalEnv(cv_name cv)=SOME(CIIndAll cv caps))(source_passFormers pass) /\
   source_generationReady g /\
   ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   source_ctxNumParams ctx<=(LENGTH(source_genPrefix g)) /\
   base=APPEND(source_ctxParams ctx)holes /\
   forest=source_posAcceptedForest(source_pureKnot mode anyFuel)pass ctx holes forests /\
   MEM (rowRoots:source_pos_tree list)forests /\
   source_passParams pass=source_ctxParams ctx /\
   genEnv=source_consBlockCtors np(source_passCtors pass)(source_flattenEnv(source_passEnv pass)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval blocks /\
   source_lfpContainerSupportedState S genEnv next(APPEND blocks[D]) /\
   source_lfpShapeCoverage(APPEND blocks[D]) /\
   source_resultMapM(source_classFormerTy genEnv(source_passFormers pass))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_classRecTysOk(source_pureKnot mode anyFuel)genEnv g recK(source_bs_recs(source_passShape pass))stream(source_readClasses rd)=INR gens /\
   recOf=source_classRecOf(source_readClasses rd)gens ==>
   ?owner calleeMember calleeIdx calleeValue.
    owner<1+LENGTH(source_posForest forest) /\
    calleeMember<source_lfpWidth(source_posDatum blocks D rows owner) /\
    st_mem S calleeIdx(source_lfpIndexSpace S(source_posDatum blocks D rows owner)
     (source_posAmbientLevels blocks D rows phi rootPhi owner)
     (source_posTrueFrame S cval normalEnv phi ctx rows initial (LENGTH(source_genPrefix g)) (source_consValues prefix baseRho) owner)calleeMember) /\
    source_posAmbientCheckedClassTag S cval normalEnv phi rootPhi ctx blocks D rows initial (LENGTH(source_genPrefix g)) (source_consValues prefix baseRho)
     (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[D])g rd)
     (source_storedClassLevels(APPEND blocks[D])g rd phi)(source_storedClassParams S cval normalEnv phi baseRho prefix g rd)
     (source_storedClassMember(APPEND blocks[D])g rd)(source_pureKnot mode anyFuel)genEnv (source_passShape pass)(MAP cv_type (source_passFormers pass))
     (source_storedClassMajor g rd)owner calleeMember calleeIdx calleeValue pred /\
    ((owner=0 /\ st_mem S calleeValue(st_app S(X calleeMember)calleeIdx)) \/
     (source_posDepth forest rows 0<source_posDepth forest rows owner /\
      ?frame. source_posAmbientNodeAdmissible S cval normalEnv phi rootPhi ctx base blocks D rows initial (LENGTH(source_genPrefix g)) (source_consValues prefix baseRho) owner
       (c_nestAddOwn(st_core S)G 0(source_lfpWidth D)(source_lfpIndexSpace S D rootPhi initial)X)frame /\
      st_mem S calleeValue(st_app S(source_lfpCarrier S(source_posDatum blocks D rows owner)
       (source_posAmbientLevels blocks D rows phi rootPhi owner)frame calleeMember)calleeIdx)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `GSat S cval normalEnv(source_variableContext(APPEND(source_ctxParams ctx)holes))phi rootCandidate`
   ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `rootCandidate=source_lfpFrame S D rootPhi initial X`] THEN
    MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF;
     GSYM(ASSUME `D=source_recordedLfpData S priorval(source_flattenEnv fe)ctx iws(source_passShape pass)outs`);
     GSYM(ASSUME `cval=source_recordedFormerReadings S priorval(source_flattenEnv fe)ctx iws
      (source_passShape pass)outs(source_passFormers pass)`);
     GSYM(ASSUME `normalEnv=source_flattenEnv(source_passEnv pass)`)]
     (SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`fe:source_full_env`;`inputShape:source_block_shape`;
      `isRec:bool`;`pass:source_block_pass`;`source_pureKnot mode anyFuel`;`ctx:source_nest_ctx`;`holes:kexpr list`;
      `iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`;`phi:kname->num`;
      `rootPhi:kname->num`;`initial:num->V`;`X:num->V`]SOURCE_PASS_AMBIENT_CANDIDATE_CONTEXT)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[GSYM(ASSUME `source_lfpLparams D=source_ctxLps ctx`)] THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN

  SUBGOAL_THEN `GSat S cval normalEnv(source_variableContext base)phi(source_lfpFrame S D rootPhi initial X)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `base=APPEND(source_ctxParams ctx)holes`;
     GSYM(ASSUME `rootCandidate=source_lfpFrame S D rootPhi initial X`)] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(source_anyfuel_fitted_root_fields_spec SOURCE_ANYFUEL_FITTED_PASS_ROOT_CLASSIFIED_PAYLOAD
   ["count",`(LENGTH(source_readClasses rd))`;
    "data",`(source_storedClassData(APPEND blocks[D])g rd)`;
    "levels",`(source_storedClassLevels(APPEND blocks[D])g rd phi)`;
    "graphParams",`(source_storedClassParams S cval normalEnv phi baseRho prefix g rd)`;
    "member",`(source_storedClassMember(APPEND blocks[D])g rd)`;
    "tup",`(source_classPoint S(source_storedClassData(APPEND blocks[D])g rd)(source_storedClassLevels(APPEND blocks[D])g rd phi)(source_storedClassMember(APPEND blocks[D])g rd))`;
    "generated",`(source_genClasses g)`;
    "tys",`(MAP cv_type(source_passFormers pass))`;
    "c",`callerClass:num`;
    "m",`callerMember:num`;
    "idx",`callerIdx:V`;
    "candidate",`rootCandidate:num->V`;
    "reference",`rootReference:num->V`;
    "roots",`rowRoots:source_pos_tree list`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC))] THEN
  SUBGOAL_THEN `LENGTH(source_take(FST(q:num#num#num))(fields:V list))=FST q` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_TAKE_LENGTH_EQ THEN
    MP_TAC(ASSUME `FST(q:num#num#num)<LENGTH(fields:V list)`) THEN MESON_TAC[LT_IMP_LE];ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx 0<=source_hiAt ctx 0+FST(q:num#num#num)` ASSUME_TAC THENL
   [REWRITE_TAC[LE_ADD];ALL_TAC] THEN
  SUBGOAL_THEN `source_posFieldLeaf ctx[]leaf forest` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_FIELD_LEAF_MONO THEN EXISTS_TAC `rowRoots:source_pos_tree list` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
     X_GEN_TAC `u:source_pos_tree` THEN DISCH_TAC THEN
     REWRITE_TAC[ASSUME `forest=source_posAcceptedForest(source_pureKnot mode anyFuel)pass ctx holes forests`;
      SOURCE_POS_ACCEPTED_FOREST;MEM_APPEND] THEN DISJ1_TAC THEN
     REWRITE_TAC[SOURCE_FLAT_MEMBER] THEN EXISTS_TAC `rowRoots:source_pos_tree list` THEN
     CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpNames D=source_memberNames(source_passShape pass)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `source_lfpNames D=source_ctxNames ctx`;
     ASSUME `source_ctxNames ctx=source_memberNames(source_passShape pass)`];ALL_TAC] THEN
  MP_TAC(source_anyfuel_fitted_root_fields_spec SOURCE_ANYFUEL_FITTED_EXECUTED_CALLEE_METADATA
   ["current",`D:source_lfp_datum`;"tys",`MAP cv_type(source_passFormers pass)`;
    "targetClass",`FST(SND(q:num#num#num))`;"c",`source_callRecursor rd(FST(SND(q:num#num#num)))`;
    "major",`source_getDefault(source_genClasses g)(FST(SND(q:num#num#num)))source_defaultMajor`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;REFL_TAC;
   REWRITE_TAC[GSYM(ASSUME `recOf=source_classRecOf(source_readClasses rd)gens`)] THEN FIRST_ASSUM ACCEPT_TAC];
   REWRITE_TAC[ASSUME `source_passParams pass=source_ctxParams ctx`] THEN
   DISCH_THEN(fun th->MAP_EVERY ASSUME_TAC(CONJUNCTS th))] THEN
  SUBGOAL_THEN `GSat S cval normalEnv(source_variableContext(source_ctxParams ctx))phi
   (source_dropFrame(delta+LENGTH(APPEND(fields:V list)args))
    (source_consValues(APPEND fields args)(source_consValues prefix baseRho)))` ASSUME_TAC THENL
   [REWRITE_TAC[SPECL[`APPEND(fields:V list)args`;`delta:num`;`source_consValues prefix baseRho`]SOURCE_DROP_FRAME_ADDED_PREFIX] THEN
    FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  (fun goal ->
   let findeq lhs = List.find(fun th->try aconv(fst(dest_eq(concl th)))lhs with Failure _->false)(List.map snd(fst goal)) in
   let norm=[GSYM(findeq `LENGTH(fields:V list)`);findeq `LENGTH(vs:kexpr list)`;
    findeq `LENGTH(tele:kexpr list)`;findeq `LENGTH(source_take(FST(q:num#num#num))(fields:V list))`;
    SOURCE_CONS_VALUES_APPEND;LENGTH_APPEND;LENGTH;ADD_ASSOC] in
   (RULE_ASSUM_TAC(REWRITE_RULE norm) THEN
    (fun goal ->
     let predth=List.find(fun th->try aconv(fst(dest_eq(concl th)))`pred:V` with Failure _->false)(List.map snd(fst goal)) in
     let th=REWRITE_RULE norm(source_anyfuel_fitted_root_fields_spec SOURCE_ANYFUEL_POS_AMBIENT_ROOT_FIELD_PREDECESSOR
   ["evalEnv",`normalEnv:kenv`;
    "current",`D:source_lfp_datum`;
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
    "rho",`rootCandidate:num->V`;
    "ys",`APPEND(source_take(FST(q:num#num#num))(fields:V list))args`;
    "candidate",`source_consValues(APPEND(source_take(FST(q:num#num#num))(fields:V list))args)rootCandidate`;
    "hi",`source_hiAt ctx 0`;
    "m",`source_storedClassMember(APPEND blocks[D])g rd(source_callRecursor rd(FST(SND(q:num#num#num))))`;
    "value",`spine_apps S(EL(FST(q:num#num#num))fields)args`;
    "d",`source_hiAt ctx 0+FST(q:num#num#num)`;
    "nf",`nd:kexpr`;
    "f",`source_fieldOpenImages(source_nestHoleImg ctx([]:source_nest_hole list))(source_hiAt ctx 0)(LENGTH(source_genPrefix g))`;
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
    "indexReference",`source_consValues(args:V list)(source_consValues(source_take(FST(q:num#num#num))fields)rootReference)`;
    "idx",`source_classPoint S(source_storedClassData(APPEND blocks[D])g rd)(source_storedClassLevels(APPEND blocks[D])g rd phi)(source_storedClassMember(APPEND blocks[D])g rd)(source_callRecursor rd(FST(SND(q:num#num#num))))(MAP(\a. interp S cval normalEnv(source_readAt(LENGTH(source_genPrefix g)+LENGTH(APPEND(fields:V list)args))a)phi(source_consValues(APPEND(fields:V list)args)(source_consValues prefix baseRho)))indices)`]) in
     (MP_TAC th THEN ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;REFL_TAC;
        REWRITE_TAC[GSYM predth] THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[ASSUME `LENGTH(source_genPrefix g)=LENGTH(source_ctxParams ctx)+delta`;ADD_ASSOC] THEN REFL_TAC];
       REWRITE_TAC[GSYM predth] THEN DISCH_THEN(X_CHOOSE_THEN `owner:num` (fun th->MAP_EVERY ASSUME_TAC(CONJUNCTS th)))] THEN
      MAP_EVERY EXISTS_TAC[`owner:num`;`source_storedClassMember(APPEND blocks[D])g rd(source_callRecursor rd(FST(SND(q:num#num#num))))`;`source_classPoint S(source_storedClassData(APPEND blocks[D])g rd)(source_storedClassLevels(APPEND blocks[D])g rd phi)(source_storedClassMember(APPEND blocks[D])g rd)(source_callRecursor rd(FST(SND(q:num#num#num))))(MAP(\a. interp S cval normalEnv(source_readAt(LENGTH(source_genPrefix g)+LENGTH(APPEND(fields:V list)args))a)phi(source_consValues(APPEND(fields:V list)args)(source_consValues prefix baseRho)))indices)`;`spine_apps S(EL(FST(q:num#num#num))fields)args`] THEN
      REWRITE_TAC norm THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)goal))goal)
);;
let source_anyfuel_fitted_root_all_fields_predecessor_theorems=[
 "SOURCE_ANYFUEL_FITTED_ROOT_ALL_FIELDS_PREDECESSOR",SOURCE_ANYFUEL_FITTED_ROOT_ALL_FIELDS_PREDECESSOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_fitted_root_all_fields_predecessor_theorems;;
