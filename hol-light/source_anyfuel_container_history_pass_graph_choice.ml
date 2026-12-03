(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_accepted_root_records;;
open Source_anyfuel_container_graph_bound;;
open Source_anyfuel_container_history_pass_erased_decoding;;
open Source_anyfuel_prefix;;
open Source_class_decoding_identity;;
open Source_class_graph;;
open Source_container_decoded_recovery;;
open Source_container_history_installed_state;;
open Source_container_history_state;;
open Source_container_lfp_state;;
open Source_container_static_state;;
open Source_generated_class_bounds;;
open Source_pass_decoded_recovery;;
open Source_recorded_lfp_data;;
open Source_stored_injection_law;;
open Source_stored_lfp_names;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_PASS_GRAPH_DECODING_CHOICE = prove
 (`!S priorval priorBlocks cval env blocks mode anyFuel fe p isRec q tys g rd k j u xs phi rho prefix np ctx holes iws outs current nested block rules jj ys ds pins st l.
   let major=source_storedClassMajor g rd k in
   let D=source_storedClassData blocks g rd k in let m=source_storedClassMember blocks g rd k in
   source_lfpInjectionCoverage S blocks /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_generationReady g /\ source_genSlots g=source_readSlots rd /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)priorval priorBlocks /\
   source_verifiedChecks mode /\ source_anyFuelPrefix ds pins fe /\
   (isRec <=> source_blockRawRec(source_passShape q)) /\
   source_nestUniform ctx(source_passCtors q)=INR T /\
   source_nestRoot(source_pureKnot mode anyFuel)(source_flattenEnv(source_passEnv q))ctx holes(source_passCtors q)
    source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)(source_flattenEnv(source_passEnv q))ctx(source_passCtors q)outs=INR T /\
   source_lfpPositiveIndexCoverage blocks /\
   st_mem S u(source_fittedClassUnion S(LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)
    (source_storedClassLevels blocks g rd phi)(source_storedClassParams S cval env phi rho prefix g rd)
    (source_storedClassMember blocks g rd)) /\
   source_classDecoded S(LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)
    (source_storedClassLevels blocks g rd phi)(source_storedClassParams S cval env phi rho prefix g rd)
    (source_storedClassMember blocks g rd)u(l,(jj,ys)) /\
   rd=source_passReading q /\
   current=source_recordedLfpData S priorval(source_flattenEnv fe)ctx iws(source_passShape q)outs /\
   blocks=APPEND priorBlocks[current] /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)(Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) /\
   source_genRecCheck(source_pureKnot mode anyFuel)env(source_passShape q)nested(source_passParams q)(source_passTable q)
    rd(source_passClasses q)(source_passFormers q)block=INR rules /\
   source_genElim g=source_structElimLevel(source_bs_elim(source_passShape q))(source_bs_large(source_passShape q)) /\
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_checkBlockPass (source_pureKnot mode anyFuel) fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs (source_pureKnot mode anyFuel) env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_classesCtors (source_pureKnot mode anyFuel) env(source_passShape q)tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_containerHistoryInstalledState S env cval blocks /\
   source_classDecoded S(LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)
    (source_storedClassLevels blocks g rd phi)(source_storedClassParams S cval env phi rho prefix g rd)
    (source_storedClassMember blocks g rd)u(k,(j,xs)) ==>
   (k,(j,xs))=(l,(jj,ys)) \/
   !v v'. st_mem S v(source_generatedBound S(source_storedClassData blocks g rd)
      (source_storedClassMember blocks g rd)g rd prefix u) /\
    st_mem S v'(source_generatedBound S(source_storedClassData blocks g rd)
      (source_storedClassMember blocks g rd)g rd prefix u) ==> v=v'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpNames current=source_memberNames(source_passShape q)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_RAW] THEN
    MP_TAC(SPECL[`source_passShape q`;`source_passFormers q`;`Env_find(source_flattenEnv(source_passEnv q))`;
      `ctx:source_nest_ctx`;`holes:kexpr list`]Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC th THEN REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;SOURCE_LFP_CONTAINER_STATIC_STATE] THEN STRIP_TAC)
   [ASSUME `source_containerHistoryInstalledState S(source_flattenEnv fe)priorval priorBlocks`;
    ASSUME `source_containerHistoryInstalledState S env cval blocks`] THEN
  SUBGOAL_THEN `source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_STATE];ALL_TAC] THEN
  SUBGOAL_THEN `k<LENGTH(source_readClasses rd)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_DECODED;FST];ALL_TAC] THEN
  SUBGOAL_THEN `source_callClass rd k<LENGTH(source_genClasses g)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
     `env:kenv`;`tys:kexpr list`;`g:source_class_gen`;`k:num`]SOURCE_PASS_CALL_CLASS_BOUND) THEN
    REWRITE_TAC[GSYM(ASSUME `rd=source_passReading q`)] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_CASES_TAC `Level_eval phi(source_genElim g)=0` THENL
   [DISJ2_TAC THEN MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_ACCEPTED_GENERATED_BOUND) THEN
    REWRITE_TAC[GSYM(ASSUME `rd=source_passReading q`)] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];ASM_REWRITE_TAC[st_typeU] THEN DISCH_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`source_generatedBound S(source_storedClassData blocks g rd)
      (source_storedClassMember blocks g rd)g rd prefix u`]ST_MEM_UNIV_ZERO) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  DISJ1_TAC THEN
  SUBGOAL_THEN `(k:num)=l` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`LENGTH(source_readClasses rd)`;`source_storedClassData blocks g rd`;
     `source_storedClassLevels blocks g rd phi`;`source_storedClassParams S cval env phi rho prefix g rd`;
     `source_storedClassMember blocks g rd`;`u:V`;`k:num`;`j:num`;`xs:V list`;`l:num`;`jj:num`;`ys:V list`]
     SOURCE_CLASS_DECODING_EQUALITY) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];MESON_TAC[]];ALL_TAC] THEN
  UNDISCH_TAC `(k:num)=l` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  ASM_CASES_TAC `source_lfpLevel(source_storedClassData blocks g rd k)(source_storedClassLevels blocks g rd phi k)=0` THENL
   [MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_PASS_ERASED_DECODING_UNIQUE) THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];SIMP_TAC[PAIR_EQ]];ALL_TAC] THEN
  MP_TAC(INST[`source_pureKnot mode anyFuel`,`r:source_calls`](SPEC_ALL SOURCE_PASS_CONTAINER_DECODED_RECOVERY_RECORD)) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
   (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_lfpInjectionLaw S(source_storedClassData blocks g rd k)` ASSUME_TAC THENL
   [UNDISCH_TAC `source_lfpInjectionCoverage S blocks` THEN REWRITE_TAC[SOURCE_LFP_INJECTION_COVERAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `source_storedClassData blocks g rd k`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CLASS_DECODING_NONZERO THEN
  MAP_EVERY EXISTS_TAC[`S:st_ops`;`LENGTH(source_readClasses rd)`;`source_storedClassData blocks g rd`;
   `source_storedClassLevels blocks g rd phi`;`source_storedClassParams S cval env phi rho prefix g rd`;
   `source_storedClassMember blocks g rd`;`u:V`] THEN ASM_REWRITE_TAC[]);;
let source_anyfuel_container_history_pass_graph_choice_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_PASS_GRAPH_DECODING_CHOICE",SOURCE_ANYFUEL_CONTAINER_HISTORY_PASS_GRAPH_DECODING_CHOICE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_history_pass_graph_choice_theorems;;
