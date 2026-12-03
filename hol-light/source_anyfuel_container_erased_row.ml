(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_accepted_root_records;;
open Source_anyfuel_container_generated_arities;;
open Source_anyfuel_prefix;;
open Source_container_decoded_recovery;;
open Source_container_lfp_state;;
open Source_erased_ctor_positions;;
open Source_erased_selected_major;;
open Source_generated_stored_arities;;
open Source_generated_stored_maps;;
open Source_major_ctor_source;;
open Source_nest_context;;
open Source_pass_decoded_recovery;;
open Source_recorded_lfp_data;;
open Source_stored_lfp_signature;;
open Source_stored_lfp_state;;

let SOURCE_ANYFUEL_PASS_CONTAINER_ERASED_DECODED_ROW = prove
 (`!S priorval priorBlocks cval env blocks mode anyFuel fe p isRec q tys g rd k j u xs phi rho prefix np ctx holes iws outs current nested block rules.
   let major=source_storedClassMajor g rd k in
   let D=source_storedClassData blocks g rd k in let m=source_storedClassMember blocks g rd k in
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
    (source_storedClassMember blocks g rd)u(k,(j,xs)) ==>
   ?former caps cv nf. D=current /\ j=0 /\ source_majorMember major=SOME m /\
    m<LENGTH(source_ctxNames ctx) /\ source_bs_large(source_passShape q) /\
    source_majorCtors major=source_ms_ctors(source_blockMemberAt(source_passShape q)m) /\
    source_majorLevels major=MAP LParam(source_lfpLparams D) /\
    source_lfpFormerRecord S D env cval /\ source_lfpFormerEntry D env m(source_majorInd major)former caps /\
    source_nthOption(source_lfpNames D)m=SOME(source_majorInd major) /\
    source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
    source_nthOption(source_majorCtors major)j=SOME(cv,nf) /\
    source_classCtorOf (source_pureKnot mode anyFuel) env(source_passShape q)tys rd(source_genClasses g)(source_callClass rd k)(cv,nf)=
     INR(source_callCtor g rd k j) /\
    source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
    source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
    source_lfpCtorResult D m j cv nf /\ source_lfpCtorReturnGuard D m cv nf /\
    source_targetCtorLevels major cv=source_majorLevels major /\
    cv_lparams cv=source_lfpLparams D /\ source_nameNodup(source_lfpLparams D) /\
    MEM D blocks /\ m<source_lfpMembers D /\
    source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpNames current=source_memberNames(source_passShape q)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_RAW] THEN
    MP_TAC(SPECL[`source_passShape q`;`source_passFormers q`;`Env_find(source_flattenEnv(source_passEnv q))`;
      `ctx:source_nest_ctx`;`holes:kexpr list`]Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(INST[`source_pureKnot mode anyFuel`,`r:source_calls`](SPEC_ALL SOURCE_PASS_CONTAINER_DECODED_RECOVERY_RECORD)) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPEC_ALL SOURCE_ANYFUEL_PASS_CONTAINER_GENERATED_STORED_ARITIES) THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `cv_lparams former=source_lfpLparams(source_storedClassData blocks g rd k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_LEVEL_PARAMS_LOOKUP;SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(source_storedClassMajor g rd k)(source_genClasses g)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_STORED_CLASS_MAJOR;SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFormerRecords S(source_flattenEnv fe)priorval priorBlocks` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CONTAINER_READING_STATE;SOURCE_LFP_CONTAINER_FORMER_STATE];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
    `source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `ctx:source_nest_ctx`;`holes:kexpr list`;`iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`;
    `current:source_lfp_datum`;`source_storedClassData blocks g rd k`;`source_storedClassMember blocks g rd k`;
    `env:kenv`;`np:num`;`tys:kexpr list`;`g:source_class_gen`;`source_storedClassMajor g rd k`;
    `former:constant_val`;`caps:ind_caps`;`nested:bool`;`block:constant_info list`;
    `rules:(constant_val#source_target_major#kexpr list)list`;`phi:kname->num`]SOURCE_ERASED_SELECTED_MAJOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM SOURCE_STORED_CLASS_DATA;GSYM SOURCE_STORED_CLASS_MEMBER;GSYM SOURCE_STORED_CLASS_LEVELS] THEN
    ASM_MESON_TAC[];
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC(CONJUNCTS th))] THEN
  SUBGOAL_THEN `source_storedClassMember blocks g rd k<LENGTH(source_bs_members(source_passShape q))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
      `env:kenv`;`tys:kexpr list`;`source_genClasses g`]SOURCE_BLOCK_PASS_CTOR_SOURCE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `source_storedClassMajor g rd k`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
    MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
      `source_storedClassMajor g rd k`;`source_storedClassMember blocks g rd k`]SOURCE_PASS_OWN_MAJOR_ROW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `j=0` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_SINGLE_CTOR_ROW_INDEX THEN MAP_EVERY EXISTS_TAC
     [`source_passShape q`;`source_storedClassMember blocks g rd k`;`cv:constant_val`;`nf:num`] THEN
    ASM_MESON_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MAP_EVERY EXISTS_TAC[`former:constant_val`;`caps:ind_caps`;`cv:constant_val`;`nf:num`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;
let source_anyfuel_container_erased_row_theorems=[
 "SOURCE_ANYFUEL_PASS_CONTAINER_ERASED_DECODED_ROW",SOURCE_ANYFUEL_PASS_CONTAINER_ERASED_DECODED_ROW];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_erased_row_theorems;;
