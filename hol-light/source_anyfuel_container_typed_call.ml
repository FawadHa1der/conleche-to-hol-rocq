(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_container_callee_metadata;;
open Source_anyfuel_prefix;;
open Source_container_call_bound;;
open Source_container_fitted_call;;
open Source_container_generated_record;;
open Source_container_lfp_state;;
open Source_generated_call_callee;;
open Source_generated_callee_selection;;
open Source_generated_caller_rows;;
open Source_generated_class_bounds;;
open Source_generated_stored_maps;;
open Source_pass_major_openers;;
open Source_selected_motive_run;;
open Spine_model;;

let SOURCE_ANYFUEL_CONTAINER_GENERATED_TYPED_CALL = prove
 (`!g c x ty fvs res ws ihs S cval env phi rho prefix fields prior l vs indices args mode anyFuel fe p isRec pass tys ca blocks current priorval priorBlocks recK stream gens us rhs.
   let q=source_getDefault(source_ihRows x)l(0,(0,0)) in
   let t=FST(SND q) in
   let tag=source_callRecursor (source_passReading pass) t in
   let data=source_storedClassData blocks g (source_passReading pass) in
   let classLevels=source_storedClassLevels blocks g (source_passReading pass) phi in
   let params=source_storedClassParams S cval env phi rho prefix g (source_passReading pass) in
   let member=source_storedClassMember blocks g (source_passReading pass) in
   let D=data tag in let m=member tag in
   let d=LENGTH(source_genPrefix g)+source_ctorNumFields x in
   let base=source_consValues prefix rho in
   let target=source_consValues args(source_consValues fields base) in
   let iv=MAP(\a. interp S cval env(source_readAt(d+LENGTH vs)a)phi target)indices in
   let v=interp S cval env(source_readAt(d+LENGTH vs)(mkAppN(source_getDefault fvs(FST q)(EBVar 0))vs))phi target in
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape pass) /\
   source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_resultMapM(source_classFormerTy env(source_passFormers pass))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_classRecTysOk (source_pureKnot mode anyFuel) env g recK(source_bs_recs(source_passShape pass))stream(source_readClasses (source_passReading pass))=INR gens /\
   source_classGenRule g(source_classRecOf(source_readClasses (source_passReading pass))gens)us c x=SOME rhs /\
   source_genNumParams g=source_bs_nP(source_passShape pass) /\ source_genSlots g=source_readSlots (source_passReading pass) /\
   MEM x(source_getDefault(source_genCtors g)c []) /\
   source_consBlockCtors(source_bs_nP(source_passShape pass))(source_passCtors pass)(source_flattenEnv(source_passEnv pass))=env /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_checkBlockPass (source_pureKnot mode anyFuel) fe p isRec=INR pass /\
   source_classesNfs (source_pureKnot mode anyFuel) env(source_passShape pass)tys(source_passTable pass)(source_passClasses pass)=INR(source_genClasses g) /\
   MEM ca(source_majorCtors(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   source_classCtorOf (source_pureKnot mode anyFuel) env(source_passShape pass)tys(source_passReading pass)(source_genClasses g)c ca=INR x /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\ source_lfpPositiveIndexCoverage blocks /\
   SetTheory S /\ EnvModel_pred S env cval /\ source_generationReady g /\
   source_goodFields S cval env phi rho(source_readFields 0(source_genPrefix g)) /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_minorTy g c x(LENGTH(source_genPrefix g))=SOME ty /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_optionMapM(source_ihType g x(LENGTH(source_genPrefix g))fvs ws)
    (list_of_seq(\i. i)(LENGTH(source_ihRows x)))=SOME ihs /\
   source_rawFieldFrames(LENGTH(source_genPrefix g))(MAP source_eraseFVarTys(APPEND(MAP source_fvarTypeD fvs)ihs)) /\
   source_fvarRange(source_ordinaryConclusion g c x fvs res)<=d+LENGTH ihs /\
   source_bvarBound(source_ordinaryConclusion g c x fvs res)=0 /\
   GradedDenoted S cval env(source_readAt(LENGTH(source_genPrefix g))ty)phi base /\
   source_spineFit S cval env phi base(source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))fields /\
   l<LENGTH(source_ihRows x) /\ source_callRowReady g x fvs ws l /\
   source_spineFit S cval env phi(source_consValues fields base)(source_take l(source_readFields d ihs))prior /\
   source_ihParts g t(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))d=SOME(vs,indices) /\
   source_spineFit S cval env phi(source_consValues fields base)(source_readFields d(MAP source_fvarTypeD vs))args ==>
   (st_mem S(source_callTarget S cval env phi(source_classPoint S data classLevels member)rho
     (source_callRow g (source_passReading pass) x fvs ws q)prefix fields args)
    (source_fittedClassUnion S(LENGTH(source_readClasses (source_passReading pass)))data classLevels params member) /\
    source_generatedBound S data member g (source_passReading pass) prefix
    (source_callTarget S cval env phi(source_classPoint S data classLevels member)rho
     (source_callRow g (source_passReading pass) x fvs ws q)prefix fields args)=
   spine_apps S(interp S cval env(source_readAt d(source_motVar g t))phi(source_consValues(APPEND prefix fields)rho))
    (APPEND iv[v]))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`env:kenv`;`source_passShape pass`;`tys:kexpr list`;`source_passReading pass`;
    `g:source_class_gen`;`c:num`;`ca:constant_val#num`;`x:source_class_ctor`]SOURCE_READY_CALLER_NORMAL_RANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `entry:source_nest_ctor_nf` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`env:kenv`;`source_passShape pass`;`tys:kexpr list`;`source_passReading pass`;
    `source_genClasses g`;`c:num`;`ca:constant_val#num`;`x:source_class_ctor`;`l:num`]SOURCE_CLASS_CTOR_RECURSIVE_ROW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`pass:source_block_pass`;
    `env:kenv`;`tys:kexpr list`;`source_genClasses g`]SOURCE_PASS_CLASSES_OPENERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`pass:source_block_pass`;
    `env:kenv`;`g:source_class_gen`;`recK:num`;`stream:constant_val list`;`gens:constant_val list`]
    SOURCE_PASS_GENERATED_RECURSOR_COUNT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_passReading pass`;`gens:constant_val list`;`us:klevel list`;
    `c:num`;`x:source_class_ctor`;`rhs:kexpr`;`l:num`]SOURCE_GENERATED_RULE_CALLEE_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_lfpStoredRecords S env cval blocks` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_RECORDS];ALL_TAC] THEN
  MP_TAC(SPECL[`source_passReading pass`;`FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`]
    SOURCE_CALL_RECURSOR_CLASS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`pass:source_block_pass`;
    `env:kenv`;`tys:kexpr list`;`g:source_class_gen`]SOURCE_PASS_GENERATED_CLASS_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))<LENGTH(source_genClasses g)`
    ASSUME_TAC THENL [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `?A i. MEM A blocks /\ source_nthOption(source_lfpNames A)i=
    SOME(source_majorInd(source_getDefault(source_genClasses g)
      (FST(SND(source_getDefault(source_ihRows x)l(0,(0,0)))))source_defaultMajor))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
      `cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;
      `source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`pass:source_block_pass`;`tys:kexpr list`;
      `g:source_class_gen`;`source_passReading pass`;
      `source_callRecursor(source_passReading pass)(FST(SND(source_getDefault(source_ihRows x)l(0,(0,0)))))`;
      `source_bs_nP(source_passShape pass)`]SOURCE_PASS_CONTAINER_GENERATED_STORED_RECORD) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_STORED_CLASS_MAJOR] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;`mode:source_mode`;`anyFuel:num`;
    `fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`pass:source_block_pass`;`tys:kexpr list`;
    `g:source_class_gen`;`FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
    `source_bs_nP(source_passShape pass)`]SOURCE_ANYFUEL_CONTAINER_SELECTED_CALLEE_METADATA) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
    (X_CHOOSE_THEN `cs:(constant_val#num)list` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`pass:source_block_pass`;
    `g:source_class_gen`;`FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`]SOURCE_PASS_SELECTED_MOTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `s:num`) THEN
  MP_TAC(SPECL[`g:source_class_gen`;`FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;`s:num`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`]
    SOURCE_READY_SELECTED_MAJOR_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ifvs:kexpr list`(X_CHOOSE_TAC `major:kexpr`)) THEN
  CONJ_TAC THENL
   [(fun goal->let args=List.map(vsubst[`source_pureKnot mode anyFuel`,`r:source_calls`;`source_passReading pass`,`rd:source_class_read`])
      (fst(strip_forall(concl SOURCE_CONTAINER_ACCEPTED_FITTED_CALL))) in
     MP_TAC(SPECL args SOURCE_CONTAINER_ACCEPTED_FITTED_CALL)goal);
    (fun goal->let args=List.map(vsubst[`source_pureKnot mode anyFuel`,`r:source_calls`;`source_passReading pass`,`rd:source_class_read`])
      (fst(strip_forall(concl SOURCE_CONTAINER_ACCEPTED_CALL_BOUND))) in
     MP_TAC(SPECL args SOURCE_CONTAINER_ACCEPTED_CALL_BOUND)goal)] THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;ASSUME `(blocks:source_lfp_datum list)=APPEND priorBlocks[current]`] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_anyfuel_container_typed_call_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_GENERATED_TYPED_CALL",SOURCE_ANYFUEL_CONTAINER_GENERATED_TYPED_CALL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_typed_call_theorems;;
