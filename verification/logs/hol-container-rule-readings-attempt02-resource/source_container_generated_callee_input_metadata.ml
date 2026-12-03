(* The actual accepted caller selects its callee signature, index arity
   and assigned name without requiring a recursive argument witness. *)
open Con_leche;;
open Source_container_lfp_state;;
open Source_container_executed_call_member;;
open Source_container_typed_call;;
open Source_recorded_call_arity;;
open Source_generated_caller_rows;;
open Source_container_call_records;;
open Source_container_callee_metadata;;
open Source_generated_callee_selection;;
open Source_generated_rule_calls;;
open Source_nest_context;;
open Source_pass_major_openers;;
open Source_selected_motive_run;;
let SOURCE_CONTAINER_GENERATED_CALLEE_INPUT_METADATA = prove
 (`!g c x fvs res ws S cval env phi rho prefix l vs indices
     mode fe p isRec pass tys ca blocks current priorval priorBlocks recK stream gens us rhs.
   let q=source_getDefault(source_ihRows x)l(0,(0,0)) in
   let t=FST(SND q) in
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape pass) /\
   source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_resultMapM(source_classFormerTy env(source_passFormers pass))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_classRecTysOk (source_core mode) env g recK(source_bs_recs(source_passShape pass))stream(source_readClasses (source_passReading pass))=INR gens /\
   source_classGenRule g(source_classRecOf(source_readClasses (source_passReading pass))gens)us c x=SOME rhs /\
   source_genNumParams g=source_bs_nP(source_passShape pass) /\ source_genSlots g=source_readSlots (source_passReading pass) /\
   MEM x(source_getDefault(source_genCtors g)c []) /\
   source_consBlockCtors(source_bs_nP(source_passShape pass))(source_passCtors pass)(source_flattenEnv(source_passEnv pass))=env /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_checkBlockPass (source_core mode) fe p isRec=INR pass /\
   source_classesNfs (source_core mode) env(source_passShape pass)tys(source_passTable pass)(source_passClasses pass)=INR(source_genClasses g) /\
   MEM ca(source_majorCtors(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   source_classCtorOf (source_core mode) env(source_passShape pass)tys(source_passReading pass)(source_genClasses g)c ca=INR x /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   SetTheory S /\ EnvModel_pred S env cval /\ source_generationReady g /\
   source_goodFields S cval env phi rho(source_readFields 0(source_genPrefix g)) /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   l<LENGTH(source_ihRows x) /\
   source_ihParts g t(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))(LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,indices) ==>
   LENGTH indices=source_majorNumIndices(source_getDefault(source_genClasses g)t source_defaultMajor) /\
   ?s ifvs major name.
    source_motiveSlot(SourceClassRead(source_genSlots g)[])t=SOME s /\
    source_genMajor g t(LENGTH(source_genPrefix g))=SOME(ifvs,major) /\
    source_classRecOf(source_readClasses(source_passReading pass))gens t=SOME name`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_core mode`;`env:kenv`;`source_passShape pass`;`tys:kexpr list`;`source_passReading pass`;
    `g:source_class_gen`;`c:num`;`ca:constant_val#num`;`x:source_class_ctor`]SOURCE_READY_CALLER_NORMAL_RANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `entry:source_nest_ctor_nf` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`source_core mode`;`env:kenv`;`source_passShape pass`;`tys:kexpr list`;`source_passReading pass`;
    `source_genClasses g`;`c:num`;`ca:constant_val#num`;`x:source_class_ctor`;`l:num`]SOURCE_CLASS_CTOR_RECURSIVE_ROW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`pass:source_block_pass`;
    `env:kenv`;`tys:kexpr list`;`source_genClasses g`]SOURCE_PASS_CLASSES_OPENERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`pass:source_block_pass`;
    `env:kenv`;`g:source_class_gen`;`recK:num`;`stream:constant_val list`;`gens:constant_val list`]
    SOURCE_PASS_GENERATED_RECURSOR_COUNT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_passReading pass`;`gens:constant_val list`;`us:klevel list`;
    `c:num`;`x:source_class_ctor`;`rhs:kexpr`;`l:num`]SOURCE_GENERATED_RULE_CALLEE_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;`mode:source_mode`;
    `fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`pass:source_block_pass`;`tys:kexpr list`;
    `g:source_class_gen`;`FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
    `source_bs_nP(source_passShape pass)`]SOURCE_CONTAINER_SELECTED_CALLEE_METADATA) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
    (X_CHOOSE_THEN `cs:(constant_val#num)list` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`pass:source_block_pass`;
    `g:source_class_gen`;`FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`]SOURCE_PASS_SELECTED_MOTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `s:num`) THEN
  MP_TAC(SPECL[`g:source_class_gen`;`FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;`s:num`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`]
    SOURCE_READY_SELECTED_MAJOR_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ifvs:kexpr list`(X_CHOOSE_TAC `major:kexpr`)) THEN
  SUBGOAL_THEN `source_lfpStoredRecords S env cval blocks` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_RECORDS];ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`source_core mode`,`r:source_calls`;
    `pass:source_block_pass`,`q:source_block_pass`;
    `FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`,`t:num`;
    `source_bs_nP(source_passShape pass)`,`np:num`])
    (fst(strip_forall(concl SOURCE_CONTAINER_EXECUTED_CALL_MEMBER))))SOURCE_CONTAINER_EXECUTED_CALL_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];DISCH_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `g:source_class_gen`;`source_passReading pass`;`FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
    `cv:constant_val`;`caps:ind_caps`]SOURCE_CONTAINER_CLASS_CALL_RECORD) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [(fun goal->let args=List.map(vsubst[`source_core mode`,`r:source_calls`;
      `source_storedClassData blocks g(source_passReading pass)(source_callRecursor(source_passReading pass)(FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))))`,`D:source_lfp_datum`;
      `source_storedClassMember blocks g(source_passReading pass)(source_callRecursor(source_passReading pass)(FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))))`,`m:num`])
      (fst(strip_forall(concl SOURCE_RECORDED_CALL_INDEX_ARITY))) in
     MP_TAC(SPECL args SOURCE_RECORDED_CALL_INDEX_ARITY)goal) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ASM_MESON_TAC[];
    MAP_EVERY EXISTS_TAC[`s:num`;`ifvs:kexpr list`;`major:kexpr`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL[`g:source_class_gen`;`source_classRecOf(source_readClasses(source_passReading pass))gens`;
      `us:klevel list`;`c:num`;`x:source_class_ctor`;`rhs:kexpr`]SOURCE_GENERATED_RULE_CALL_ROWS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `result:kexpr`
      (X_CHOOSE_THEN `walked:kexpr list` STRIP_ASSUME_TAC))) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`FST(source_getDefault(source_ihRows x)l(0,(0,0)))`;
      `FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
      `SND(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`]) THEN
    ASM_REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[MEM_EL];MESON_TAC[]]]);;
let source_container_generated_callee_input_metadata_theorems=["SOURCE_CONTAINER_GENERATED_CALLEE_INPUT_METADATA",SOURCE_CONTAINER_GENERATED_CALLEE_INPUT_METADATA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED CALLEE INPUT METADATA VERIFIED] %s\n%!" name)source_container_generated_callee_input_metadata_theorems;;
