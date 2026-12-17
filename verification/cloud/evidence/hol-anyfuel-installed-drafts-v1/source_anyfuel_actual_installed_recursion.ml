(* The same accepted-pass witnesses supply every selected installed row and its actual generated computation. Uncompiled source draft. *)
open Con_leche;;
open Source_accepted_candidate;;
open Source_eta_names_block;;
open Source_container_history_installed_state;;
open Source_container_lfp_state;;
open Source_container_static_state;;
open Source_recorded_lfp_data;;
open Source_stored_lfp_data;;
open Source_anyfuel_container_history_actual_recursor_state_literal;;
open Source_anyfuel_installed_row_tag;;
open Source_anyfuel_fitted_graph_realized;;

let SOURCE_ANYFUEL_ACTUAL_INSTALLED_RECURSION = prove
 (`!S priorval ds pins base p mode anyFuel q blocks nested block generated.
   source_genRecCheck(source_pureKnot mode anyFuel)(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_passShape q)nested(source_passParams q)(source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block=INR generated /\
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv base)priorval blocks /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockPass(source_pureKnot mode anyFuel)base p(source_blockRawRec p)=INR q /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) ==>
   ?ctx hs outs st g stream gens.
    ((source_blockRawRec p <=> source_blockRawRec(source_passShape q)) /\
    source_blockNestCtx(source_passShape q)(source_passFormers q)(Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs) /\
    source_nestUniform ctx(source_passCtors q)=INR T /\
    source_nestRoot(source_pureKnot mode anyFuel)(source_flattenEnv(source_passEnv q))ctx hs(source_passCtors q)source_emptyNestState=INR(outs,st) /\
    source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)(source_flattenEnv(source_passEnv q))ctx(source_passCtors q)outs=INR T /\
    source_passKinds q=MAP(MAP FST)outs /\ source_passNormals q=MAP(MAP SND)outs /\
    source_containerHistoryInstalledState S
     (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))
     (source_recordedCtorReadings S priorval(source_flattenEnv base)
      (source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))
      (source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs)
     (APPEND blocks[source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\
    source_lfpCtorValueCoverage S(source_recordedCtorReadings S priorval(source_flattenEnv base)(source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))(source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs)(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(APPEND blocks[source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\
    source_lfpPositiveIndexCoverage(APPEND blocks[source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\ source_lfpInjectionCoverage S(APPEND blocks[source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\
    source_classesNfs (source_pureKnot mode anyFuel) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_passShape q)(MAP cv_type(source_passFormers q))(source_passTable q)
     (source_passClasses q)=INR(source_genClasses g) /\
    source_classesCtors (source_pureKnot mode anyFuel) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_passShape q)(MAP cv_type(source_passFormers q))(source_passReading q)
     (source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
    source_resultMapM(source_classFormerTy (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
    source_generationReady g /\
    ALL(source_keyFunctional(\x. cv_name(source_ctorVal x)))(source_genCtors g) /\
    source_genNumParams g=source_bs_nP(source_passShape q) /\ source_genParams g=source_passParams q /\
    source_genSlots g=source_readSlots(source_passReading q) /\
    source_genElim g=source_structElimLevel(source_bs_elim(source_passShape q))(source_bs_large(source_passShape q)) /\
    source_classRecTysOk (source_pureKnot mode anyFuel) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))) g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))
      stream(source_readClasses(source_passReading q))=INR gens /\
    source_classRecsRulesOk (source_pureKnot mode anyFuel) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_classFeR(source_passShape q)(source_genClasses g)gens
      (source_readClasses(source_passReading q))(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))))g
      (source_classRecOf(source_readClasses(source_passReading q))gens)gens(source_readClasses(source_passReading q))=INR generated
    /\ (!phi baseRho prefix.
      let cval=source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q) in
      let next=source_recordedCtorReadings S priorval(source_flattenEnv base)cval(source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs in
      let genEnv=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)) in
      let current=source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs in
      let rd=source_passReading q in
      source_goodFields S next genEnv phi baseRho(source_readFields 0(source_genPrefix g)) /\
      source_spineFit S next genEnv phi baseRho(source_readFields 0(source_genPrefix g))prefix ==>
      source_fittedGraphKit S next genEnv(APPEND blocks[current])phi baseRho g rd prefix)
    /\ (let normalEnv=source_flattenEnv(source_passEnv q) in
        let normalval=source_recordedFormerReadings S priorval(source_flattenEnv base)ctx
          source_positiveIndexLevels(source_passShape q)outs(source_passFormers q) in
        let next=source_recordedCtorReadings S priorval(source_flattenEnv base)normalval normalEnv
          ctx source_positiveIndexLevels(source_passShape q)outs in
        let genEnv=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)normalEnv in
        let current=source_recordedLfpData S priorval(source_flattenEnv base)ctx
          source_positiveIndexLevels(source_passShape q)outs in
        let finalEnv=source_consBlockRecsT(Env_find genEnv)(source_passShape q)0 generated genEnv in
        let finalval=source_graphRecReadings S next genEnv(APPEND blocks[current])g(source_passReading q)generated in
        source_containerHistoryInstalledState S finalEnv finalval(APPEND blocks[current]) /\
        source_containerAvailableHistoryState S normalval normalEnv /\
        GradedTransfer S normalval normalEnv finalval finalEnv /\
        source_retainedNames next genEnv finalval finalEnv /\ MEM current(APPEND blocks[current]))) /\
    (!j row phi rho us prefix i v.
 let normalEnv=source_flattenEnv(source_passEnv q) in
        let normalval=source_recordedFormerReadings S priorval(source_flattenEnv base)ctx
          source_positiveIndexLevels(source_passShape q)outs(source_passFormers q) in
        let next=source_recordedCtorReadings S priorval(source_flattenEnv base)normalval normalEnv
          ctx source_positiveIndexLevels(source_passShape q)outs in
        let genEnv=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)normalEnv in
        let current=source_recordedLfpData S priorval(source_flattenEnv base)ctx
          source_positiveIndexLevels(source_passShape q)outs in
        let finalEnv=source_consBlockRecsT(Env_find genEnv)(source_passShape q)0 generated genEnv in
        let finalval=source_graphRecReadings S next genEnv(APPEND blocks[current])g(source_passReading q)generated in
let psi=Level_substFn phi(cv_lparams(FST row))us in
 let rd=source_passReading q in
 let c=source_getDefault(source_readClasses rd)j 0 in
 let tag=source_callRecursor rd c in
   let z=c_unionTagged(st_core S)tag i v in
   let data=source_storedClassData (APPEND blocks[current]) g rd in
   let levels=source_storedClassLevels (APPEND blocks[current]) g rd psi in
   let params=source_storedClassParams S next genEnv psi (\i. st_empty S) prefix g rd in
   let member=source_storedClassMember (APPEND blocks[current]) g rd in
   let point=source_classPoint S data levels member in
   let domain=source_fittedClassUnion S(LENGTH(source_readClasses rd))data levels params member in
   let decode=source_classDecoded S(LENGTH(source_readClasses rd))data levels params member in
   let pred=source_fittedClassPredecessors S(LENGTH(source_readClasses rd))data levels params member
     (source_generatedCall S next genEnv psi point (\i. st_empty S)(source_callData g rd)prefix) in
   let graph=c_graph(st_core S)(source_fittedGraphAt S next genEnv (APPEND blocks[current]) psi (\i. st_empty S) g rd prefix) in
   let D=data tag in let m=member tag in
   source_nthOption generated j=SOME row /\
 source_spineFit S next genEnv psi(\i. st_empty S)(source_readFields 0(source_genPrefix g))prefix /\
 st_mem S z domain ==>
   Env_find finalEnv(cv_name(FST row))=
   SOME(CIRec(FST row)(source_majorIdxAt(source_passShape q)j)(source_rulePrefixAt(source_passShape q)j)
    (source_tgtStoredRules(Env_find genEnv)(FST row)(source_rulePrefixAt(source_passShape q)j)
     (FST(SND row))(SND(SND row)))) /\
   source_goodFields S next genEnv psi(\i. st_empty S)(source_readFields 0(source_genPrefix g)) /\
   ?fvs major indices.
    (source_nthOption(source_readClasses rd)j=SOME c /\
  source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
  source_classGenRecTy g c=SOME(cv_type(FST row)) /\
  i=source_classPoint S data levels member tag indices /\
  LENGTH prefix=LENGTH(source_genPrefix g) /\ LENGTH indices=LENGTH fvs /\
  source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
   (levels tag)(params tag)(source_lfpIndices D m)indices /\
  source_spineFit S next genEnv psi(\i. st_empty S)(source_recursorFields g fvs major)
   (APPEND prefix(APPEND indices[v])) /\
  spine_apps S(interp S finalval finalEnv(EConst(cv_name(FST row))us)phi rho)
   (APPEND prefix(APPEND indices[v]))=
   source_fittedGraphAt S next genEnv (APPEND blocks[current]) psi(\i. st_empty S)g rd prefix
    (c_unionTagged(st_core S)tag i v)) /\
   st_mem S (spine_apps S(interp S finalval finalEnv(EConst(cv_name(FST row))us)phi rho)
   (APPEND prefix(APPEND indices[v])))(source_generatedBound S data member g rd prefix z) /\
   (?k fields. decode z(tag,(k,fields))) /\
   (!k fields. decode z(tag,(k,fields)) ==>
    (spine_apps S(interp S finalval finalEnv(EConst(cv_name(FST row))us)phi rho)
   (APPEND prefix(APPEND indices[v])))=spine_apps S(source_generatedMinorValue S g rd prefix tag k)
      (APPEND fields(source_generatedIHValues S next genEnv psi point (\i. st_empty S) prefix fields
        (graph(pred(tag,(k,fields))))g rd tag k))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_RECURSOR_STATE_LITERAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`
   (X_CHOOSE_THEN `hs:kexpr list`
   (X_CHOOSE_THEN `outs:((source_nest_kind list#kexpr)list)list`
   (X_CHOOSE_THEN `st:source_nest_state`
   (X_CHOOSE_THEN `g:source_class_gen`
   (X_CHOOSE_THEN `stream:constant_val list`
   (X_CHOOSE_THEN `gens:constant_val list`
   (fun accepted -> MAP_EVERY EXISTS_TAC[
     `ctx:source_nest_ctx`;
     `hs:kexpr list`;
     `outs:((source_nest_kind list#kexpr)list)list`;
     `st:source_nest_state`;
     `g:source_class_gen`;
     `stream:constant_val list`;
     `gens:constant_val list`] THEN
    CONJ_TAC THENL [ACCEPT_TAC accepted;STRIP_ASSUME_TAC accepted])))))))) THEN
  FIRST_X_ASSUM(fun th ->
   if List.map(fun v->fst(dest_var v))(fst(strip_forall(concl th)))=["phi";"baseRho";"prefix"]
   then LABEL_TAC "actual_prefix_kit" th else failwith "Expected actual fitted prefix kit") THEN
  UNDISCH_TAC `source_containerHistoryInstalledState S(source_flattenEnv base)priorval blocks` THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;SOURCE_LFP_CONTAINER_SUPPORTED_STATE;
    SOURCE_LFP_CONTAINER_STATIC_STATE] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  UNDISCH_TAC `source_containerHistoryInstalledState S (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))
     (source_recordedCtorReadings S priorval(source_flattenEnv base)
     (source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))
     (source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs)
     (APPEND blocks[source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs])` THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;SOURCE_LFP_CONTAINER_STATIC_STATE] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `source_lfpNames (source_recordedLfpData S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs)=source_memberNames(source_passShape q)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_NAMES] THEN
    MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`base:source_full_env`;`p:source_block_shape`;
      `source_blockRawRec p`;`q:source_block_pass`]SOURCE_BLOCK_PASS_CTOR_RUN) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `before:kenv` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "checked_env") (K ALL_TAC)))) THEN
    MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`source_flattenEnv base`;`p:source_block_shape`;
      `source_blockRawRec p`;`before:kenv`;`source_passFormers q`;`source_passShape q`;
      `ctx:source_nest_ctx`;`hs:kexpr list`]SOURCE_ACCEPTED_CONTEXT_LAYOUT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
      USE_THEN "checked_env" (fun th -> ONCE_REWRITE_TAC[GSYM th]) THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th -> ACCEPT_TAC(CONJUNCT1(CONJUNCT2 th)))];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;
    `priorval:kname->(kname->num)->V`;
    `blocks:source_lfp_datum list`;
    `source_recordedCtorReadings S priorval(source_flattenEnv base)
     (source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))
     (source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs`;
    `source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))`;
    `APPEND blocks[source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]`;
    `source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs`;
    `mode:source_mode`;
    `anyFuel:num`;
    `base:source_full_env`;
    `p:source_block_shape`;
    `source_blockRawRec p`;
    `q:source_block_pass`;
    `MAP cv_type(source_passFormers q)`;
    `g:source_class_gen`;
    `source_bs_nP(source_passShape q)`;
    `phi:kname->num`;
    `stream:constant_val list`;
    `gens:constant_val list`;
    `generated:(constant_val#source_target_major#kexpr list)list`;
    `source_classRecOf(source_readClasses(source_passReading q))gens`;
    `source_classFeR(source_passShape q)(source_genClasses g)gens(source_readClasses(source_passReading q))(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))`;
    `j:num`;
    `row:constant_val#source_target_major#kexpr list`;
    `prefix:V list`;
    `i:V`;
    `v:V`;
    `nested:bool`;
    `block:constant_info list`;
    `us:klevel list`;
    `rho:num->V`]SOURCE_ANYFUEL_INSTALLED_ROW_TAG) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[REFL_TAC;FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `major:kexpr`
    (X_CHOOSE_THEN `indices:V list` (LABEL_TAC "representative")))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`major:kexpr`;`indices:V list`] THEN
  CONJ_TAC THENL [USE_THEN "representative" ACCEPT_TAC;USE_THEN "representative" STRIP_ASSUME_TAC] THEN
  USE_THEN "actual_prefix_kit" (MP_TAC o SPECL[`Level_substFn phi(cv_lparams(FST(row:constant_val#source_target_major#kexpr list)))us`;`\i:num. st_empty S`;`prefix:V list`]) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;
    `source_recordedCtorReadings S priorval(source_flattenEnv base)
     (source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))
     (source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs`;
    `source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))`;
    `APPEND blocks[source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]`;
    `Level_substFn phi(cv_lparams(FST(row:constant_val#source_target_major#kexpr list)))us`;
    `\i:num. st_empty S`;
    `g:source_class_gen`;
    `source_passReading q`;
    `prefix:V list`;
    `source_callRecursor(source_passReading q)(source_getDefault(source_readClasses(source_passReading q))j 0)`;
    `i:V`;
    `v:V`;
    `spine_apps S(interp S(source_graphRecReadings S (source_recordedCtorReadings S priorval(source_flattenEnv base)
     (source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))
     (source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))) (APPEND blocks[source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs])g(source_passReading q)generated)
     (source_consBlockRecsT(Env_find(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))))(source_passShape q)0 generated(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))))
     (EConst(cv_name(FST(row:constant_val#source_target_major#kexpr list)))us)phi rho)(APPEND prefix(APPEND indices[v]))`]SOURCE_ANYFUEL_FITTED_GRAPH_TAG_RESULT) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;

let source_anyfuel_actual_installed_recursion_theorems=[
 "SOURCE_ANYFUEL_ACTUAL_INSTALLED_RECURSION",SOURCE_ANYFUEL_ACTUAL_INSTALLED_RECURSION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL ACTUAL INSTALLED RECURSION VERIFIED] %s\n%!" name)source_anyfuel_actual_installed_recursion_theorems;;
