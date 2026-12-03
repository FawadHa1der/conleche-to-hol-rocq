(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_accepted_root_records;;
open Source_anyfuel_container_decoded_parameters;;
open Source_anyfuel_container_erased_row;;
open Source_anyfuel_container_history_actual_payload_unique;;
open Source_anyfuel_prefix;;
open Source_class_decoding_identity;;
open Source_class_graph;;
open Source_container_history_installed_state;;
open Source_container_history_state;;
open Source_container_lfp_state;;
open Source_container_static_state;;
open Source_ctor_universe_values;;
open Source_eta_names_block;;
open Source_generated_stored_maps;;
open Source_pass_decoded_parameters;;
open Source_pass_erased_row;;
open Source_recorded_lfp_data;;
open Source_stored_lfp_data;;
open Source_stored_positive_indices;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_PASS_ERASED_DECODING_UNIQUE = prove
 (`!S priorval priorBlocks cval env blocks mode anyFuel fe p isRec q tys g rd k j u xs phi rho prefix np ctx holes iws outs current nested block rules jj ys ds pins st.
   let major=source_storedClassMajor g rd k in
   let D=source_storedClassData blocks g rd k in let m=source_storedClassMember blocks g rd k in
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
    (source_storedClassMember blocks g rd)u(k,(jj,ys)) /\
   rd=source_passReading q /\
   current=source_recordedLfpData S priorval(source_flattenEnv fe)ctx iws(source_passShape q)outs /\
   blocks=APPEND priorBlocks[current] /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)(Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) /\
   source_genRecCheck(source_pureKnot mode anyFuel)env(source_passShape q)nested(source_passParams q)(source_passTable q)
    rd(source_passClasses q)(source_passFormers q)block=INR rules /\
   source_genElim g=source_structElimLevel(source_bs_elim(source_passShape q))(source_bs_large(source_passShape q)) /\
   ~(Level_eval phi(source_genElim g)=0) /\ source_lfpLevel D(source_storedClassLevels blocks g rd phi k)=0 /\
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   source_checkBlockPass (source_pureKnot mode anyFuel) fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs (source_pureKnot mode anyFuel) env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_classesCtors (source_pureKnot mode anyFuel) env(source_passShape q)tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_callClass rd k<LENGTH(source_genClasses g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\
   source_classDecoded S(LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)
    (source_storedClassLevels blocks g rd phi)(source_storedClassParams S cval env phi rho prefix g rd)
    (source_storedClassMember blocks g rd)u(k,(j,xs)) ==> j=jj /\ xs=ys`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpNames current=source_memberNames(source_passShape q)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_RAW] THEN
    MP_TAC(SPECL[`source_passShape q`;`source_passFormers q`;`Env_find(source_flattenEnv(source_passEnv q))`;
      `ctx:source_nest_ctx`;`holes:kexpr list`]Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPEC_ALL SOURCE_ANYFUEL_PASS_CONTAINER_ERASED_DECODED_ROW) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `jj=0` ASSUME_TAC THENL
   [MP_TAC(INST[`jj:num`,`j:num`;`ys:V list`,`xs:V list`](SPEC_ALL SOURCE_ANYFUEL_PASS_CONTAINER_ERASED_DECODED_ROW)) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];MESON_TAC[]];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`LENGTH(source_readClasses rd)`;`source_storedClassData blocks g rd`;
    `source_storedClassLevels blocks g rd phi`;`source_storedClassParams S cval env phi rho prefix g rd`;
    `source_storedClassMember blocks g rd`;`u:V`;`k:num`;`j:num`;`xs:V list`;`k:num`;`jj:num`;`ys:V list`]
    SOURCE_CLASS_DECODING_EQUALITY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `idx:V` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL SOURCE_ANYFUEL_PASS_CONTAINER_DECODED_PARAMETER_FIT) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;GSYM(ASSUME `rd=source_passReading q`)] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  SUBGOAL_THEN `Level_substFn(source_storedClassLevels blocks g rd phi k)
    (source_lfpLparams(source_storedClassData blocks g rd k))
    (MAP LParam(source_lfpLparams(source_storedClassData blocks g rd k)))=
    source_storedClassLevels blocks g rd phi k` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_STORED_CLASS_LEVELS;SOURCE_DECLARED_SUBST_RESTRICT];ALL_TAC] THEN
  SUBGOAL_THEN `~(source_lfpIndexLevel(source_storedClassData blocks g rd k)
    (source_storedClassLevels blocks g rd phi k)(source_storedClassMember blocks g rd k)=0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_POSITIVE_INDEX_COVERAGE;SOURCE_LFP_POSITIVE_INDICES];ALL_TAC] THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `before:kenv` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;
    `fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`source_flattenEnv(source_passEnv q)`;
    `source_passFormers q`;`source_passShape q`;`ctx:source_nest_ctx`;`holes:kexpr list`;
    `source_passCtors q`;`source_passSorts q`;`mode:source_mode`;`anyFuel:num`;`outs:((source_nest_kind list#kexpr)list)list`;
    `st:source_nest_state`;`iws:(kname->num)->num->num`;`priorBlocks:source_lfp_datum list`;
    `source_storedClassData blocks g rd k`;`source_storedClassLevels blocks g rd phi k`;
    `source_storedClassMember blocks g rd k`;`j:num`;`cv:constant_val`;`nf:num`;
    `MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))
      (source_majorArgs(source_storedClassMajor g rd k))`;`idx:V`;`xs:V list`;`ys:V list`]
    SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_ERASED_PAYLOAD_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM SOURCE_LFP_LEVEL;GSYM SOURCE_STORED_CLASS_PARAMS] THEN
    MAP_EVERY (fun th -> ASSUME_TAC(REWRITE_RULE
      [SOURCE_CLASS_FIT;
       ASSUME `rd=source_passReading q`;
       ASSUME `(blocks:source_lfp_datum list)=APPEND priorBlocks[current]`;
       ASSUME `current=source_recordedLfpData S priorval(source_flattenEnv fe)ctx iws(source_passShape q)outs`;
       ASSUME `env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))`;
       ASSUME `source_flattenEnv(source_passEnv q)=before`;
       ASSUME `source_storedClassData blocks g rd k=current`;
       ASSUME `source_majorCtors(source_storedClassMajor g rd k)=
        source_ms_ctors(source_blockMemberAt(source_passShape q)(source_storedClassMember blocks g rd k))`;
       ASSUME `j=0`;ASSUME `jj=0`] th))
     [ASSUME `source_nthOption(source_majorCtors(source_storedClassMajor g rd k))j=SOME(cv,nf)`;
      ASSUME `source_classFit S(source_storedClassData blocks g rd)(source_storedClassLevels blocks g rd phi)
       (source_storedClassParams S cval env phi rho prefix g rd)(source_storedClassMember blocks g rd)k idx j xs`;
      ASSUME `source_classFit S(source_storedClassData blocks g rd)(source_storedClassLevels blocks g rd phi)
       (source_storedClassParams S cval env phi rho prefix g rd)(source_storedClassMember blocks g rd)k idx jj ys`] THEN
    ASM_REWRITE_TAC[];MESON_TAC[]]);;
let source_anyfuel_container_history_pass_erased_decoding_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_PASS_ERASED_DECODING_UNIQUE",SOURCE_ANYFUEL_CONTAINER_HISTORY_PASS_ERASED_DECODING_UNIQUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_history_pass_erased_decoding_theorems;;
