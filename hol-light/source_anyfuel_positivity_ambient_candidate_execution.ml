(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Set_model_nested_indices;;
open Source_anyfuel_positivity_ambient_fixed_indices;;
open Source_anyfuel_positivity_ambient_parameter_fit;;
open Source_anyfuel_prefix;;
open Source_checked_class_tag;;
open Source_fitted_candidate_execution;;
open Source_positivity_ambient_graph_relation;;

let source_anyfuel_ambient_candidate_execution_spec th bindings =
 ISPECL(List.map(fun v->try List.assoc(fst(dest_var v))bindings with Not_found->v)
  (fst(strip_forall(concl th))))th;;

let SOURCE_ANYFUEL_POS_AMBIENT_CANDIDATE_EXECUTION = prove
 (`!S priorval priorBlocks next genEnv blocks current r fe p isRec q tys g rd k j xs psi candidate X idx np phi graphParams D m trueFrame recK stream gens envR rules normalEnv cval rootPhi mode anyFuel ctx tbl base roots rows initial dt target b G caller.
   let major=source_storedClassMajor g rd k in
   SetTheory S /\ GradedEnvModel S normalEnv cval /\ source_envScoped normalEnv /\
   (!k. source_callsSound S cval normalEnv phi(source_pureKnot mode k)) /\
   source_lfpParamSat S current rootPhi initial /\
   source_lfpFormerRecords S normalEnv cval(APPEND priorBlocks[current]) /\
   source_lfpStoredRecords S normalEnv cval priorBlocks /\ source_posExpansionScope normalEnv priorBlocks(source_ctxNames ctx) /\
   source_lfpCtorSyntaxCoverage normalEnv priorBlocks /\ source_lfpCtorReturnGuardCoverage normalEnv priorBlocks /\ source_lfpCtorResultCoverage normalEnv priorBlocks /\ ALL(source_posPositiveContainerKey ctx)(source_posForest roots) /\
   source_lfpConstructorCoverage S normalEnv priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   source_lfpNameCoverage normalEnv cval priorBlocks /\ source_ctxFind ctx=Env_find normalEnv /\
   source_lfpNames current=source_ctxNames ctx /\ LENGTH base=source_hiAt ctx 0 /\
   source_posBoundCertifiedForest(source_pureKnot mode anyFuel)normalEnv ctx tbl base roots /\
   ALL(source_posLeafKey ctx)(source_posForest roots) /\
   rows=source_posAnnotateForest roots 1 0 /\ b<1+LENGTH(source_posForest roots) /\
   source_posAmbientNodeAdmissible S cval normalEnv phi rootPhi ctx base priorBlocks current rows initial dt target b G candidate /\
   genEnv=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs r genEnv(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_classesCtors r genEnv(source_passShape q)tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   rd=source_passReading q /\
   source_posAmbientCheckedClassTag S cval normalEnv phi rootPhi ctx priorBlocks current rows initial dt target
    (LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)(source_storedClassLevels blocks g rd phi)
    graphParams(source_storedClassMember blocks g rd)r genEnv(source_passShape q)tys(source_storedClassMajor g rd)
    b m idx(source_lfpInjection D psi m j xs)caller /\
   k=source_graphCallerTag S caller /\ D=source_posDatum priorBlocks current rows b /\
   psi=source_posAmbientLevels priorBlocks current rows phi rootPhi b /\
   trueFrame=source_posTrueFrame S cval normalEnv phi ctx rows initial dt target b /\
   source_lfpContainerSupportedState S genEnv next blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage genEnv blocks /\ source_lfpCtorReturnGuardCoverage genEnv blocks /\
   source_lfpCtorResultCoverage genEnv blocks /\
   source_classRecTysOk r genEnv g recK(source_bs_recs(source_passShape q))stream(source_readClasses rd)=INR gens /\
   source_classRecsRulesOk r genEnv envR g(source_classRecOf(source_readClasses rd)gens)
    gens(source_readClasses rd)=INR rules /\
   source_lfpFit S D psi candidate X m idx j xs /\
   c_inTupleSpace(st_core S)(source_lfpLevel D psi)(source_lfpWidth D)(source_lfpIndexSpace S D psi trueFrame)X ==>
   ?former caps cv nf fs rhs.
    source_lfpFormerRecord S D genEnv next /\ source_lfpFormerEntry D genEnv m(source_majorInd major)former caps /\
    source_nthOption(source_lfpNames D)m=SOME(source_majorInd major) /\
    source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)next genEnv /\
    source_nthOption(source_majorCtors major)j=SOME(cv,nf) /\
    source_classCtorOf r genEnv(source_passShape q)tys rd(source_genClasses g)(source_callClass rd k)(cv,nf)=
     INR(source_callCtor g rd k j) /\
    source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
    source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
    source_targetCtorLevels major cv=source_majorLevels major /\
    cv_lparams cv=source_lfpLparams D /\ source_nameNodup(source_lfpLparams D) /\
    MEM D blocks /\ m<source_lfpMembers D /\
    source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
    Env_find genEnv(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    LENGTH xs=nf /\ LENGTH xs=source_ctorNumFields(source_callCtor g rd k j) /\
    source_nthOption(source_lfpFields D m)j=SOME fs /\ LENGTH fs=nf /\
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi
     (source_lfpFrame S D psi candidate X)fs xs /\
    source_lfpCtorReturnGuard D m cv nf /\ source_lfpCtorResult D m j cv nf /\
    source_classGenRule g(source_classRecOf(source_readClasses rd)gens)
     (MAP LParam(cv_lparams(EL k gens)))(source_callClass rd k)(source_callCtor g rd k j)=SOME rhs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[
   GSYM(ASSUME `D=source_posDatum priorBlocks current rows b`);
   GSYM(ASSUME `psi=source_posAmbientLevels priorBlocks current rows phi rootPhi b`)]
   (source_anyfuel_ambient_candidate_execution_spec SOURCE_ANYFUEL_POS_AMBIENT_PARAMETER_FIT
    ["env",`normalEnv:kenv`;"blocks",`priorBlocks:source_lfp_datum list`;"params",`initial:num->V`;
     "rho",`candidate:num->V`])) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(REWRITE_RULE[
   GSYM(ASSUME `D=source_posDatum priorBlocks current rows b`);
   GSYM(ASSUME `psi=source_posAmbientLevels priorBlocks current rows phi rootPhi b`);
   GSYM(ASSUME `trueFrame=source_posTrueFrame S cval normalEnv phi ctx rows initial dt target b`)]
   (source_anyfuel_ambient_candidate_execution_spec SOURCE_ANYFUEL_POS_AMBIENT_FIXED_INDICES
    ["env",`normalEnv:kenv`;"blocks",`priorBlocks:source_lfp_datum list`;"params",`initial:num->V`;
     "rho",`candidate:num->V`])) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN
   `c_inTupleSpace(st_core S)(source_lfpLevel D psi)(source_lfpWidth D)(source_lfpIndexSpace S D psi candidate)X`
   ASSUME_TAC THENL
   [MP_TAC(ISPECL[`st_core S`;`source_lfpLevel D psi`;`source_lfpWidth D`;
     `source_lfpIndexSpace S D psi candidate`;`source_lfpIndexSpace S D psi trueFrame`]C_NEST_INDEX_SPACES) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
     DISCH_THEN(fun th->REWRITE_TAC[SPEC `X:num->V`(CONJUNCT1 th)]) THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  (let tag=REWRITE_RULE[SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG;
    GSYM(ASSUME `D=source_posDatum priorBlocks current rows b`);
    GSYM(ASSUME `psi=source_posAmbientLevels priorBlocks current rows phi rootPhi b`);
    GSYM(ASSUME `trueFrame=source_posTrueFrame S cval normalEnv phi ctx rows initial dt target b`)]
    (ASSUME `source_posAmbientCheckedClassTag S cval normalEnv phi rootPhi ctx priorBlocks current rows initial dt target
     (LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)(source_storedClassLevels blocks g rd phi)
     graphParams(source_storedClassMember blocks g rd)r genEnv(source_passShape q)tys(source_storedClassMajor g rd)
     b m idx(source_lfpInjection D psi m j xs)caller`) in
   ASSUME_TAC(CONJUNCT1(REWRITE_RULE[GSYM(ASSUME `k=source_graphCallerTag S caller`)]
    (MATCH_MP SOURCE_CHECKED_CLASS_TAG_INDEX(CONJ(ASSUME `SetTheory S`)tag))))) THEN
  MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF]
   (source_anyfuel_ambient_candidate_execution_spec SOURCE_FITTED_CANDIDATE_EXECUTION
    ["env",`genEnv:kenv`;"cval",`next:kname->(kname->num)->V`])) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_anyfuel_positivity_ambient_candidate_execution_theorems=[
 "SOURCE_ANYFUEL_POS_AMBIENT_CANDIDATE_EXECUTION",SOURCE_ANYFUEL_POS_AMBIENT_CANDIDATE_EXECUTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_positivity_ambient_candidate_execution_theorems;;
