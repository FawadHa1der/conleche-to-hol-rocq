(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_fitted_actual_root_hpredecessor;;
open Source_anyfuel_positivity_ambient_parameter_fit;;
open Source_anyfuel_positivity_ambient_true_admissible;;
open Source_anyfuel_prefix;;
open Source_checked_class_tag;;
open Source_class_frame_compatibility;;
open Source_container_generated_record;;
open Source_generated_class_bounds;;
open Source_positivity_ambient_graph_relation;;
open Source_stored_ctor_results;;
open Source_stored_ctor_syntax_state;;

let source_anyfuel_actual_true_decode_trace label goal =
 Printf.printf "[ACTUAL TRUE DECODE STEP] %s\n%!" label; ALL_TAC goal;;

let source_anyfuel_actual_true_decode_accept label goal =
 try FIRST_ASSUM ACCEPT_TAC goal with Failure msg ->
  Printf.printf "[ACTUAL TRUE DECODE RESIDUAL] %s: %s\n%s\n%!" label msg(string_of_term(snd goal));failwith msg;;

let SOURCE_ANYFUEL_FITTED_ACTUAL_TRUE_DECODE = prove
 (`!S cval normalEnv phi rootPhi baseRho g rd prefix next genEnv declarations. !oldCalls:source_calls. !pins fe mode anyFuel inputShape isRec pass native ctx current holes initial blocks forest forests rows base initialBase delta np recK stream gens priorval iws outs envR rules b D psi frame m idx j xs caller.
   source_retainedNames cval normalEnv next genEnv /\
   normalEnv=source_flattenEnv(source_passEnv pass) /\
   rd=source_passReading pass /\
   source_anyFuelPrefix declarations pins fe /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe inputShape isRec=INR pass /\
   source_natCertified S native normalEnv /\
   source_wfCertified S native normalEnv /\
   source_classesNfs(source_pureKnot mode anyFuel)genEnv(source_passShape pass)(MAP cv_type(source_passFormers pass))(source_passTable pass)(source_passClasses pass)=INR (source_genClasses g) /\
   SetTheory S /\
   source_callsSound S cval normalEnv phi(source_pureKnot mode anyFuel) /\
   source_whnfFrames(source_pureKnot mode anyFuel)normalEnv /\
   (!t. LENGTH(source_majorOpeners(source_getDefault (source_genClasses g) t source_defaultMajor))<=
    source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass)) /\
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   source_ctxNumParams ctx<=LENGTH(source_genPrefix g) /\
   source_memberNames(source_passShape pass)=source_ctxNames ctx /\
   source_retainedNames(source_lfpFrozenValues current)(source_lfpFrozenEnv current)cval normalEnv /\
   source_nameNodup(source_lfpLparams current) /\
   source_lfpNames current=source_ctxNames ctx /\
   source_lfpLparams current=source_ctxLps ctx /\
   LENGTH(source_lfpParams current)=LENGTH(source_ctxParams ctx) /\
   rootPhi=Level_substFn phi(source_lfpLparams current)(MAP LParam(source_lfpLparams current)) /\
   source_lfpParamSat S current rootPhi initial /\
   source_ctxNames ctx=source_memberNames (source_passShape pass) /\
   LENGTH(source_ctxNames ctx)=LENGTH(holes:kexpr list) /\
   source_hiAt ctx 0=LENGTH(APPEND(source_ctxParams ctx)holes) /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   GradedEnvModel S(source_flattenEnv fe)priorval /\
   (!psi. source_callsSound S priorval(source_flattenEnv fe)psi(source_pureKnot mode anyFuel)) /\
   source_blockLevelParams inputShape /\
   source_nameNodup(source_memberNames inputShape) /\
   source_blockNestCtx(source_passShape pass)(source_passFormers pass)(Env_find normalEnv)=INR(ctx,holes) /\
   cval=source_recordedFormerReadings S priorval(source_flattenEnv fe)ctx iws
    (source_passShape pass)outs(source_passFormers pass) /\
   current=source_recordedLfpData S priorval(source_flattenEnv fe)ctx iws(source_passShape pass)outs /\
   ALL(\e. source_fvarRange(source_nfType e)<=source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass))(source_passTable pass) /\
   ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)(source_passFormers pass) /\
   source_lfpLparams current=source_blockLps (source_passShape pass) /\
   LENGTH(source_lfpParams current)=source_bs_nP (source_passShape pass) /\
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
   source_lfpFormerRecords S normalEnv cval(APPEND blocks[current]) /\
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
   source_lfpTableShape current /\
   source_lfpWidth current=source_lfpMembers current /\
   source_posReadback S cval normalEnv phi ctx[](LENGTH(source_genPrefix g)) (source_consValues prefix baseRho)=
    source_lfpFrame S current rootPhi initial(source_lfpCarrier S current rootPhi initial) /\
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
   source_passParams pass=source_ctxParams ctx /\
   genEnv=source_consBlockCtors np(source_passCtors pass)(source_flattenEnv(source_passEnv pass)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval blocks /\
   source_lfpContainerSupportedState S genEnv next(APPEND blocks[current]) /\
   source_lfpShapeCoverage(APPEND blocks[current]) /\
   source_resultMapM(source_classFormerTy genEnv(source_passFormers pass))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_classRecTysOk(source_pureKnot mode anyFuel)genEnv g recK(source_bs_recs(source_passShape pass))stream(source_readClasses rd)=INR gens /\
   source_boundVariables base /\
   source_genNumParams g=source_bs_nP(source_passShape pass) /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors inputShape)) /\
   source_classesCtors(source_pureKnot mode anyFuel)genEnv(source_passShape pass)(MAP cv_type(source_passFormers pass))rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_classRecsRulesOk(source_pureKnot mode anyFuel)genEnv envR g(source_classRecOf(source_readClasses rd)gens)gens(source_readClasses rd)=INR rules /\
   source_lfpCtorSyntaxCoverage genEnv(APPEND blocks[current]) /\
   source_lfpCtorReturnGuardCoverage genEnv(APPEND blocks[current]) /\
   source_lfpCtorResultCoverage genEnv(APPEND blocks[current]) /\
   ALL2(\cs ts. source_posInstDeriv(source_pureKnot mode anyFuel)normalEnv ctx(SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs)ts)(source_passCtors pass)forests /\
   ALL(source_posPositiveContainerKey ctx)(source_posForest forest) /\
   source_lfpFullFitMono S current /\
   source_lfpLevel current rootPhi=Level_eval phi(source_ctxSort ctx) /\
   b<1+LENGTH(source_posForest forest) /\
   D=source_posDatum blocks current rows b /\
   psi=source_posAmbientLevels blocks current rows phi rootPhi b /\
   frame=source_posTrueFrame S cval normalEnv phi ctx rows initial(LENGTH(source_genPrefix g))(source_consValues prefix baseRho)b /\
   st_mem S idx(source_lfpIndexSpace S D psi frame m) /\
   source_lfpFit S D psi frame(source_lfpCarrier S D psi frame)m idx j xs /\
   source_posAmbientCheckedClassTag S cval normalEnv phi rootPhi ctx blocks current rows initial
    (LENGTH(source_genPrefix g))(source_consValues prefix baseRho)
    (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval normalEnv phi baseRho prefix g rd)
    (source_storedClassMember(APPEND blocks[current])g rd)(source_pureKnot mode anyFuel)genEnv(source_passShape pass)
    (MAP cv_type(source_passFormers pass))(source_storedClassMajor g rd)b m idx
    (source_lfpInjection D psi m j xs)caller ==>
   st_mem S caller(source_fittedClassUnion S (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval normalEnv phi baseRho prefix g rd)
    (source_storedClassMember(APPEND blocks[current])g rd)) /\
   source_classDecoded S (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval normalEnv phi baseRho prefix g rd)
    (source_storedClassMember(APPEND blocks[current])g rd) caller(source_graphCallerTag S caller,(j,xs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  source_anyfuel_actual_true_decode_trace "true-parameters" THEN
  SUBGOAL_THEN `ALL(\e. source_bvarBound e=0)(source_ctxParams ctx)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx)`) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_ANYFUEL_POS_AMBIENT_TRUE_ADMISSIBLE
   ["env",`normalEnv:kenv`;"params",`initial:num->V`;"tbl",`source_passTable pass`;
    "roots",`forest:source_pos_tree list`;"dt",`LENGTH(source_genPrefix g)`;
    "target",`source_consValues(prefix:V list)baseRho`;"G",`\(b:num) (m:num) (idx:V) (y:V). T`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]];
   DISCH_THEN(ASSUME_TAC o REWRITE_RULE[GSYM(ASSUME `frame=source_posTrueFrame S cval normalEnv phi ctx rows initial(LENGTH(source_genPrefix g))(source_consValues prefix baseRho)b`)])] THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_ANYFUEL_POS_AMBIENT_PARAMETER_FIT
   ["env",`normalEnv:kenv`;"params",`initial:num->V`;"tbl",`source_passTable pass`;
    "roots",`forest:source_pos_tree list`;"dt",`LENGTH(source_genPrefix g)`;
    "target",`source_consValues(prefix:V list)baseRho`;"G",`\(b:num) (m:num) (idx:V) (y:V). T`;"rho",`frame:num->V`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_true_decode_accept "parameter-fit";
   DISCH_THEN(ASSUME_TAC o REWRITE_RULE[GSYM(ASSUME `D=source_posDatum blocks current rows b`);
    GSYM(ASSUME `psi=source_posAmbientLevels blocks current rows phi rootPhi b`)])] THEN
  source_anyfuel_actual_root_hpred_bind `k:num` `source_graphCallerTag S caller` THEN
  (fun goal ->
   let tag=List.find(fun th->try fst(dest_const(fst(strip_comb(concl th))))="source_posAmbientCheckedClassTag" with Failure _->false)(List.map snd(fst goal)) in
   let checked=REWRITE_RULE[SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG;
    GSYM(ASSUME `D=source_posDatum blocks current rows b`);
    GSYM(ASSUME `psi=source_posAmbientLevels blocks current rows phi rootPhi b`);
    GSYM(ASSUME `frame=source_posTrueFrame S cval normalEnv phi ctx rows initial(LENGTH(source_genPrefix g))(source_consValues prefix baseRho)b`)]tag in
   let th=MATCH_MP SOURCE_CHECKED_CLASS_TAG_INDEX(CONJ(ASSUME `SetTheory S`)checked) in
   (ASSUME_TAC checked THEN MAP_EVERY ASSUME_TAC(CONJUNCTS(REWRITE_RULE[GSYM(ASSUME `k=source_graphCallerTag S caller`)]th)))goal) THEN
  source_anyfuel_actual_true_decode_trace "selected-record" THEN
  (fun goal ->
   let compat=List.find(fun th->try fst(dest_const(fst(strip_comb(concl th))))="source_classCompatible" with Failure _->false)(List.map snd(fst goal)) in
   MAP_EVERY ASSUME_TAC(CONJUNCTS(REWRITE_RULE[SOURCE_CLASS_COMPATIBLE]compat))goal) THEN
  SUBGOAL_THEN `source_lfpNames current=source_memberNames(source_passShape pass)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `source_lfpNames current=source_ctxNames ctx`;
     ASSUME `source_ctxNames ctx=source_memberNames(source_passShape pass)`];ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[GSYM(ASSUME `rd=source_passReading pass`)]
   (source_anyfuel_actual_root_hpred_spec SOURCE_PASS_CALL_CLASS_BOUND
    ["r",`source_pureKnot mode anyFuel`;"p",`inputShape:source_block_shape`;"q",`pass:source_block_pass`;
     "env",`genEnv:kenv`;"tys",`MAP cv_type(source_passFormers pass)`])) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_true_decode_accept "class-bound";DISCH_TAC] THEN
  MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF]
   (source_anyfuel_actual_root_hpred_spec SOURCE_PASS_CONTAINER_GENERATED_STORED_RECORD
    ["priorBlocks",`blocks:source_lfp_datum list`;"cval",`next:kname->(kname->num)->V`;"env",`genEnv:kenv`;
     "blocks",`APPEND (blocks:source_lfp_datum list)[current]`;"r",`source_pureKnot mode anyFuel`;"p",`inputShape:source_block_shape`;
     "q",`pass:source_block_pass`;"tys",`MAP cv_type(source_passFormers pass)`])) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;REFL_TAC];
   DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
    (fun th->MAP_EVERY ASSUME_TAC(CONJUNCTS(REWRITE_RULE[
     ASSUME `source_storedClassData(APPEND blocks[current])g rd k=D`;
     ASSUME `source_storedClassMember(APPEND blocks[current])g rd k=m`]th)))))] THEN
  SUBGOAL_THEN `source_lfpCtorSyntax D genEnv /\ source_lfpCtorResults D genEnv` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(SPEC `D:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_CTOR_SYNTAX_COVERAGE]
       (ASSUME `source_lfpCtorSyntaxCoverage genEnv(APPEND blocks[current])`))) THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC(SPEC `D:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_CTOR_RESULT_COVERAGE]
       (ASSUME `source_lfpCtorResultCoverage genEnv(APPEND blocks[current])`))) THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  source_anyfuel_actual_true_decode_trace "true-decode" THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_CHECKED_CLASS_TAG_DECODE
   ["env",`genEnv:kenv`;"cval",`next:kname->(kname->num)->V`;
    "count",`LENGTH(source_readClasses rd)`;"data",`source_storedClassData(APPEND blocks[current])g rd`;
    "levels",`source_storedClassLevels(APPEND blocks[current])g rd phi`;
    "params",`source_storedClassParams S cval normalEnv phi baseRho prefix g rd`;
    "member",`source_storedClassMember(APPEND blocks[current])g rd`;
    "r",`source_pureKnot mode anyFuel`;"compareEnv",`genEnv:kenv`;"p",`source_passShape pass`;
    "tys",`MAP cv_type(source_passFormers pass)`;"prog",`source_posAncestor rows b`;
    "us",`if b=0 then MAP LParam(source_ctxLps ctx) else source_keyLevels(source_posKey(source_posIndexedNode rows b))`;
    "ds",`if b=0 then source_ctxParams ctx else source_keyArgs(source_posKey(source_posIndexedNode rows b))`;
    "majors",`source_storedClassMajor g rd`;"phi",`psi:kname->num`;
    "n",`source_majorInd(source_storedClassMajor g rd k)`;"u",`caller:V`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_true_decode_accept "decode";DISCH_THEN ACCEPT_TAC]);;
let source_anyfuel_fitted_actual_true_decode_theorems=[
 "SOURCE_ANYFUEL_FITTED_ACTUAL_TRUE_DECODE",SOURCE_ANYFUEL_FITTED_ACTUAL_TRUE_DECODE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_fitted_actual_true_decode_theorems;;
