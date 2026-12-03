(* Successful source checking constructs the four non-totality graph laws
   at its actual installed values. The concrete predecessor induction is
   intentionally a separate obligation, not an assumption of this result. *)
open Con_leche;;
open Source_history_state;;
open Source_available_history_state;;
open Source_history_accepted_recursive_installed_state;;
open Source_history_recursive_graph_inputs;;
open Source_history_checked_graph_laws;;
let SOURCE_HISTORY_RECURSIVE_BLOCK_GRAPH_LAWS = prove
 (`!S cval ds pins base p mode q blocks nested block generated.
   source_genRecCheck(source_core mode)(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_passShape q)nested(source_passParams q)(source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block=INR generated /\
   source_lfpCtorValueCoverage S cval(source_flattenEnv base)blocks /\
   source_lfpPositiveIndexCoverage blocks /\ source_lfpInjectionCoverage S blocks /\
   SetTheory S /\ source_historyLfpInstalledState S(source_flattenEnv base)cval blocks /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockPass(source_core mode)base p(source_blockRawRec p)=INR q /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) ==>
   ?ctx hs outs st g stream gens.
    (source_blockRawRec p <=> source_blockRawRec(source_passShape q)) /\
    source_blockNestCtx(source_passShape q)(source_passFormers q)(Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs) /\
    source_nestUniform ctx(source_passCtors q)=INR T /\
    source_nestRoot(source_core mode)(source_flattenEnv(source_passEnv q))ctx hs(source_passCtors q)source_emptyNestState=INR(outs,st) /\
    source_checkAbsCtorSortsAll(source_core mode)(source_flattenEnv(source_passEnv q))ctx(source_passCtors q)outs=INR T /\
    source_passKinds q=MAP(MAP FST)outs /\ source_passNormals q=MAP(MAP SND)outs /\
    source_historyLfpInstalledState S
     (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))
     (source_recordedCtorReadings S cval(source_flattenEnv base)
      (source_recordedFormerReadings S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))
      (source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs)
     (APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\
    source_lfpCtorValueCoverage S(source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))(source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs)(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\
    source_lfpPositiveIndexCoverage(APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\ source_lfpInjectionCoverage S(APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\
    source_classesNfs (source_core mode) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_passShape q)(MAP cv_type(source_passFormers q))(source_passTable q)
     (source_passClasses q)=INR(source_genClasses g) /\
    source_classesCtors (source_core mode) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_passShape q)(MAP cv_type(source_passFormers q))(source_passReading q)
     (source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
    source_resultMapM(source_classFormerTy (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
    source_generationReady g /\
    ALL(source_keyFunctional(\x. cv_name(source_ctorVal x)))(source_genCtors g) /\
    source_genNumParams g=source_bs_nP(source_passShape q) /\ source_genParams g=source_passParams q /\
    source_genSlots g=source_readSlots(source_passReading q) /\
    source_genElim g=source_structElimLevel(source_bs_elim(source_passShape q))(source_bs_large(source_passShape q)) /\
    source_classRecTysOk (source_core mode) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))) g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))
      stream(source_readClasses(source_passReading q))=INR gens /\
    source_classRecsRulesOk (source_core mode) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_classFeR(source_passShape q)(source_genClasses g)gens
      (source_readClasses(source_passReading q))(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))))g
      (source_classRecOf(source_readClasses(source_passReading q))gens)gens(source_readClasses(source_passReading q))=INR generated /\
   (!phi rho prefix.
   let count=LENGTH(source_readClasses (source_passReading q)) in
   let data=source_storedClassData (APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) g (source_passReading q) in
   let levels=source_storedClassLevels (APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) g (source_passReading q) phi in
   let params=source_storedClassParams S (source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))(source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))) phi rho prefix g (source_passReading q) in
   let member=source_storedClassMember (APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) g (source_passReading q) in
   let point=source_classPoint S data levels member in
   let out=Level_eval phi(source_genElim g) in
   let domain=source_fittedClassUnion S count data levels params member in
   let decode=source_classDecoded S count data levels params member in
   let pred=source_fittedClassPredecessors S count data levels params member
     (source_generatedCall S (source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))(source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))) phi point rho(source_callData g (source_passReading q))prefix) in
   let bound=source_generatedBound S data member g (source_passReading q) prefix in
   let step=source_generatedStep S (source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))(source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))) phi point rho g (source_passReading q) prefix in
   source_goodFields S(source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))(source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs)(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))phi rho(source_readFields 0(source_genPrefix g)) /\
   source_spineFit S(source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))(source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs)(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))phi rho(source_readFields 0(source_genPrefix g))prefix ==>
   (!u e. st_mem S u domain /\ decode u e ==> c_subset(st_core S)(pred e)domain) /\
   (!u. st_mem S u domain ==> st_mem S(bound u)(st_typeU S out)) /\
   (!u e graph. st_mem S u domain /\ decode u e /\
     st_mem S graph(c_piSet(st_core S)(pred e)
       (\v. st_app S(c_gGraph(st_core S)out domain decode pred bound step)v)) ==>
     st_mem S(step e graph)(bound u)) /\
   (!u e f. st_mem S u domain /\ decode u e /\ decode u f ==>
     e=f \/ !v v'. st_mem S v(bound u) /\ st_mem S v'(bound u) ==> v=v'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_HISTORY_RECURSIVE_BLOCK_GRAPH_INPUTS) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `hs:kexpr list`
    (X_CHOOSE_THEN `outs:((source_nest_kind list#kexpr)list)list`(X_CHOOSE_THEN `st:source_nest_state`
    (X_CHOOSE_THEN `g:source_class_gen`(X_CHOOSE_THEN `stream:constant_val list`
    (X_CHOOSE_THEN `gens:constant_val list` STRIP_ASSUME_TAC))))))) THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`hs:kexpr list`;`outs:((source_nest_kind list#kexpr)list)list`;
    `st:source_nest_state`;`g:source_class_gen`;`stream:constant_val list`;`gens:constant_val list`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[
    `cval:kname->(kname->num)->V`,`priorval:kname->(kname->num)->V`;
    `blocks:source_lfp_datum list`,`priorBlocks:source_lfp_datum list`;
    `source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))(source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs`,`cval:kname->(kname->num)->V`;
    `source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))`,`env:kenv`;
    `APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]`,`blocks:source_lfp_datum list`;
    `base:source_full_env`,`fe:source_full_env`;
    `source_blockRawRec p`,`isRec:bool`;
    `MAP cv_type(source_passFormers q)`,`tys:kexpr list`;
    `source_passReading q`,`rd:source_class_read`;
    `hs:kexpr list`,`holes:kexpr list`;
    `source_positiveIndexLevels`,`iws:(kname->num)->num->num`;
    `source_recordedLfpData S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs`,`current:source_lfp_datum`;
    `source_blockK(source_passShape q)`,`recK:num`;
    `source_classFeR(source_passShape q)(source_genClasses g)gens(source_readClasses(source_passReading q))(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))`,`envR:kenv`;
    `generated:(constant_val#source_target_major#kexpr list)list`,`rules:(constant_val#source_target_major#kexpr list)list`])
    (fst(strip_forall(concl SOURCE_HISTORY_CHECKED_GRAPH_RECURSOR_LAWS))))SOURCE_HISTORY_CHECKED_GRAPH_RECURSOR_LAWS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ASM_REWRITE_TAC[]]);;
let source_history_recursive_graph_laws_theorems=["SOURCE_HISTORY_RECURSIVE_BLOCK_GRAPH_LAWS",SOURCE_HISTORY_RECURSIVE_BLOCK_GRAPH_LAWS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSIVE GRAPH LAWS VERIFIED] %s\n%!" name)source_history_recursive_graph_laws_theorems;;
