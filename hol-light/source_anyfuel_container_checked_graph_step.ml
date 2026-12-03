(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_container_graph_step;;
open Source_anyfuel_prefix;;
open Source_container_decoded_rule;;
open Source_container_lfp_state;;

let SOURCE_ANYFUEL_CONTAINER_CHECKED_GENERATED_STEP = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys g k j u xs phi rho prefix recK stream gens envR rules graph step.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpPositiveIndexCoverage blocks /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_classRecTysOk(source_pureKnot mode anyFuel)env g recK(source_bs_recs(source_passShape q))stream(source_readClasses(source_passReading q))=INR gens /\
   source_genNumParams g=source_bs_nP(source_passShape q) /\
   st_mem S u(source_fittedClassUnion S(LENGTH(source_readClasses(source_passReading q)))(source_storedClassData blocks g(source_passReading q))
    (source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassParams S cval env phi rho prefix g(source_passReading q))
    (source_storedClassMember blocks g(source_passReading q))) /\
   env=source_consBlockCtors (source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs(source_pureKnot mode anyFuel)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_classesCtors(source_pureKnot mode anyFuel)env(source_passShape q)tys(source_passReading q)(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_classDecoded S(LENGTH(source_readClasses(source_passReading q)))(source_storedClassData blocks g(source_passReading q))
    (source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassParams S cval env phi rho prefix g(source_passReading q))
    (source_storedClassMember blocks g(source_passReading q))u(k,(j,xs)) /\
   source_generationReady g /\ source_genSlots g=source_readSlots(source_passReading q) /\
   source_goodFields S cval env phi rho(source_readFields 0(source_genPrefix g)) /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_classRecsRulesOk(source_pureKnot mode anyFuel)env envR g(source_classRecOf(source_readClasses(source_passReading q))gens)
    gens(source_readClasses(source_passReading q))=INR rules /\
   source_fittedCallGraphArgs S(LENGTH(source_readClasses(source_passReading q)))(source_storedClassData blocks g(source_passReading q))(source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassParams S cval env phi rho prefix g(source_passReading q))(source_storedClassMember blocks g(source_passReading q))cval env phi(source_classPoint S(source_storedClassData blocks g(source_passReading q))(source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassMember blocks g(source_passReading q)))rho
    (source_callData g(source_passReading q))prefix(Level_eval phi(source_genElim g))(source_generatedBound S(source_storedClassData blocks g(source_passReading q))(source_storedClassMember blocks g(source_passReading q))g(source_passReading q)prefix)step k j xs graph /\
   source_lfpCtorResultCoverage env blocks /\ source_lfpCtorValueCoverage S cval env blocks ==>
   st_mem S(source_generatedStep S cval env phi(source_classPoint S(source_storedClassData blocks g(source_passReading q))(source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassMember blocks g(source_passReading q)))rho g(source_passReading q)prefix(k,(j,xs))graph)
    ((source_generatedBound S(source_storedClassData blocks g(source_passReading q))(source_storedClassMember blocks g(source_passReading q))g(source_passReading q)prefix)u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`source_pureKnot mode anyFuel`,`r:source_calls`])
    (fst(strip_forall(concl SOURCE_CONTAINER_PASS_DECODED_RULE_RUN))))SOURCE_CONTAINER_PASS_DECODED_RULE_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(X_CHOOSE_TAC `rhs:kexpr`)] THEN
  MP_TAC(SPECL(List.map(vsubst[`MAP LParam(cv_lparams(EL k(gens:constant_val list)))`,`us:klevel list`])
    (fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_ACCEPTED_GENERATED_STEP))))SOURCE_ANYFUEL_CONTAINER_ACCEPTED_GENERATED_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ASM_MESON_TAC[]]);;
let source_anyfuel_container_checked_graph_step_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_CHECKED_GENERATED_STEP",SOURCE_ANYFUEL_CONTAINER_CHECKED_GENERATED_STEP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_checked_graph_step_theorems;;
