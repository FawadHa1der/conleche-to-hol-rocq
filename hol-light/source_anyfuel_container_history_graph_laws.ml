(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Graded_kernel;;
open Source_accepted_root_records;;
open Source_anyfuel_container_checked_graph_step;;
open Source_anyfuel_container_graph_bound;;
open Source_anyfuel_container_history_pass_graph_choice;;
open Source_anyfuel_prefix;;
open Source_container_history_installed_state;;
open Source_container_history_state;;
open Source_container_lfp_state;;
open Source_container_static_state;;
open Source_fitted_call_hypothesis;;
open Source_fitted_class_graph;;
open Source_recorded_lfp_data;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_GRAPH_RECURSOR_LAWS = prove
 (`!S priorval priorBlocks cval env blocks mode anyFuel fe p isRec q tys g rd phi rho prefix ctx holes iws outs current nested block generated ds pins st recK stream gens envR rules.
   let count=LENGTH(source_readClasses rd) in
   let data=source_storedClassData blocks g rd in
   let levels=source_storedClassLevels blocks g rd phi in
   let params=source_storedClassParams S cval env phi rho prefix g rd in
   let member=source_storedClassMember blocks g rd in
   let point=source_classPoint S data levels member in
   let out=Level_eval phi(source_genElim g) in
   let domain=source_fittedClassUnion S count data levels params member in
   let decode=source_classDecoded S count data levels params member in
   let pred=source_fittedClassPredecessors S count data levels params member
     (source_generatedCall S cval env phi point rho(source_callData g rd)prefix) in
   let bound=source_generatedBound S data member g rd prefix in
   let step=source_generatedStep S cval env phi point rho g rd prefix in
   source_lfpInjectionCoverage S blocks /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_generationReady g /\
   source_genSlots g=source_readSlots rd /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   SetTheory S /\
   source_containerHistoryInstalledState S(source_flattenEnv fe)priorval priorBlocks /\
   source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins fe /\
   (isRec <=> source_blockRawRec(source_passShape q)) /\
   source_nestUniform ctx(source_passCtors q)=INR T /\
   source_nestRoot(source_pureKnot mode anyFuel)(source_flattenEnv(source_passEnv q))ctx holes(source_passCtors q)
    source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)(source_flattenEnv(source_passEnv q))ctx(source_passCtors q)outs=INR T /\
   source_lfpPositiveIndexCoverage blocks /\
   rd=source_passReading q /\
   current=source_recordedLfpData S priorval(source_flattenEnv fe)ctx iws(source_passShape q)outs /\
   blocks=APPEND priorBlocks[current] /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)(Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) /\
   source_genRecCheck(source_pureKnot mode anyFuel)env(source_passShape q)nested(source_passParams q)(source_passTable q)
    rd(source_passClasses q)(source_passFormers q)block=INR generated /\
   source_genElim g=source_structElimLevel(source_bs_elim(source_passShape q))(source_bs_large(source_passShape q)) /\
   env=source_consBlockCtors (source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_checkBlockPass (source_pureKnot mode anyFuel) fe p isRec=INR q /\
   source_nameNodup(source_memberNames p) /\
   source_blockLevelParams p /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs (source_pureKnot mode anyFuel) env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_classesCtors (source_pureKnot mode anyFuel) env(source_passShape q)tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_containerHistoryInstalledState S env cval blocks /\
   source_genNumParams g=source_bs_nP(source_passShape q) /\
   source_classRecTysOk(source_pureKnot mode anyFuel)env g recK(source_bs_recs(source_passShape q))stream(source_readClasses rd)=INR gens /\
   source_classRecsRulesOk(source_pureKnot mode anyFuel)env envR g(source_classRecOf(source_readClasses rd)gens) gens(source_readClasses rd)=INR rules /\
   source_goodFields S cval env phi rho(source_readFields 0(source_genPrefix g)) /\
   source_lfpCtorValueCoverage S cval env blocks ==>
   (!u e. st_mem S u domain /\ decode u e ==> c_subset(st_core S)(pred e)domain) /\
   (!u. st_mem S u domain ==> st_mem S(bound u)(st_typeU S out)) /\
   (!u e graph. st_mem S u domain /\ decode u e /\
     st_mem S graph(c_piSet(st_core S)(pred e)
       (\v. st_app S(c_gGraph(st_core S)out domain decode pred bound step)v)) ==>
     st_mem S(step e graph)(bound u)) /\
   (!u e f. st_mem S u domain /\ decode u e /\ decode u f ==>
     e=f \/ !v v'. st_mem S v(bound u) /\ st_mem S v'(bound u) ==> v=v')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpNames current=source_memberNames(source_passShape q)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_RAW] THEN
    MP_TAC(SPECL[`source_passShape q`;`source_passFormers q`;`Env_find(source_flattenEnv(source_passEnv q))`;
      `ctx:source_nest_ctx`;`holes:kexpr list`]Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC th THEN REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;SOURCE_LFP_CONTAINER_STATIC_STATE] THEN STRIP_TAC)
   [ASSUME `source_containerHistoryInstalledState S(source_flattenEnv fe)priorval priorBlocks`;
    ASSUME `source_containerHistoryInstalledState S env cval blocks`] THEN
  SUBGOAL_THEN `source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ EnvModel_pred S env cval`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_STATE;SOURCE_CONTAINER_HISTORY_STATE;GradedEnvModel];ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_FITTED_CLASS_PREDECESSORS_SUBSET THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:V` THEN DISCH_TAC THEN
    MP_TAC(SPECL(List.map(vsubst[`source_bs_nP(source_passShape q)`,`np:num`])
      (fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_ACCEPTED_GENERATED_BOUND))))SOURCE_ANYFUEL_CONTAINER_ACCEPTED_GENERATED_BOUND) THEN
    REWRITE_TAC[GSYM(ASSUME `rd=source_passReading q`)] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];MESON_TAC[]];ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC[`u:V`;`k:num`;`j:num`;`xs:V list`;`graph:V`] THEN STRIP_TAC THEN
    MP_TAC(SPECL(List.map(vsubst[
      `source_generatedStep S cval env phi(source_classPoint S(source_storedClassData blocks g rd)
        (source_storedClassLevels blocks g rd phi)(source_storedClassMember blocks g rd))rho g rd prefix`,`step:(num#num#V list)->V->V`])
      (fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_CHECKED_GENERATED_STEP))))SOURCE_ANYFUEL_CONTAINER_CHECKED_GENERATED_STEP) THEN
    REWRITE_TAC[GSYM(ASSUME `rd=source_passReading q`)] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_FITTED_CALL_GRAPH_ARGS];MESON_TAC[]];ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC[`u:V`;`k:num`;`j:num`;`xs:V list`;`l:num`;`jj:num`;`ys:V list`] THEN STRIP_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`source_bs_nP(source_passShape q)`,`np:num`;
    `generated:(constant_val#source_target_major#kexpr list)list`,`rules:(constant_val#source_target_major#kexpr list)list`])
    (fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_HISTORY_PASS_GRAPH_DECODING_CHOICE))))SOURCE_ANYFUEL_CONTAINER_HISTORY_PASS_GRAPH_DECODING_CHOICE) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];MESON_TAC[]]);;
let source_anyfuel_container_history_graph_laws_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_GRAPH_RECURSOR_LAWS",SOURCE_ANYFUEL_CONTAINER_HISTORY_GRAPH_RECURSOR_LAWS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_history_graph_laws_theorems;;
