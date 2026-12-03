(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_container_accepted_decoded_fields;;
open Source_anyfuel_container_accepted_decoded_syntax;;
open Source_anyfuel_container_typed_call;;
open Source_anyfuel_prefix;;
open Source_block_telescope;;
open Source_class_graph;;
open Source_container_decoded_value_record;;
open Source_container_lfp_state;;
open Source_context;;
open Source_generated_caller_selection;;
open Source_generated_class_bounds;;
open Source_generated_stored_maps;;

let SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_CALL = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys g k j u xs phi rho prefix recK stream gens us rhs.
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
   source_classGenRule g (source_classRecOf(source_readClasses(source_passReading q))gens) us(source_callClass(source_passReading q)k)
    (source_callCtor g(source_passReading q)k j)=SOME rhs ==>
   ?ty fvs res ws ihs.
    source_minorTy g(source_callClass(source_passReading q)k)(source_callCtor g(source_passReading q)k j)(LENGTH(source_genPrefix g))=SOME ty /\
    source_gradedTy S cval env phi(source_consValues prefix rho)(source_readAt(LENGTH(source_genPrefix g))ty) /\
    source_openPisAtFvars(source_ctorNumFields(source_callCtor g(source_passReading q)k j))(source_ctorDeclared(source_callCtor g(source_passReading q)k j))(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
    source_targetPiDomsWith fvs(source_ctorWalked(source_callCtor g(source_passReading q)k j))=SOME ws /\
    source_optionMapM(source_ihType g(source_callCtor g(source_passReading q)k j)(LENGTH(source_genPrefix g))fvs ws)
     (list_of_seq(\i. i)(LENGTH(source_ihRows(source_callCtor g(source_passReading q)k j))))=SOME ihs /\
    (!l. l<LENGTH(source_ihRows(source_callCtor g(source_passReading q)k j)) ==> source_callRowReady g(source_callCtor g(source_passReading q)k j)fvs ws l) /\
    source_rawFieldFrames(LENGTH(source_genPrefix g))(MAP source_eraseFVarTys(APPEND(MAP source_fvarTypeD fvs)ihs)) /\
    source_fvarRange(source_ordinaryConclusion g(source_callClass(source_passReading q)k)(source_callCtor g(source_passReading q)k j)fvs res)<=LENGTH(source_genPrefix g)+source_ctorNumFields(source_callCtor g(source_passReading q)k j) /\
    source_bvarBound(source_ordinaryConclusion g(source_callClass(source_passReading q)k)(source_callCtor g(source_passReading q)k j)fvs res)=0 /\
    (!l prior vs indices args.
   let row=source_getDefault(source_ihRows (source_callCtor g(source_passReading q)k j))l(0,(0,0)) in
   let t=FST(SND row) in
   let tag=source_callRecursor (source_passReading q) t in
   let data=source_storedClassData blocks g (source_passReading q) in
   let classLevels=source_storedClassLevels blocks g (source_passReading q) phi in
   let params=source_storedClassParams S cval env phi rho prefix g (source_passReading q) in
   let member=source_storedClassMember blocks g (source_passReading q) in
   let D=data tag in let m=member tag in
   let d=LENGTH(source_genPrefix g)+source_ctorNumFields (source_callCtor g(source_passReading q)k j) in
   let base=source_consValues prefix rho in
   let target=source_consValues args(source_consValues xs base) in
   let iv=MAP(\a. interp S cval env(source_readAt(d+LENGTH vs)a)phi target)indices in
   let v=interp S cval env(source_readAt(d+LENGTH vs)(mkAppN(source_getDefault fvs(FST row)(EBVar 0))vs))phi target in
   l<LENGTH(source_ihRows(source_callCtor g(source_passReading q)k j)) /\
   source_spineFit S cval env phi(source_consValues xs base)(source_take l(source_readFields d ihs))prior /\
   source_ihParts g t(SND(SND row))(source_getDefault ws(FST row)(EBVar 0))d=SOME(vs,indices) /\
   source_spineFit S cval env phi(source_consValues xs base)(source_readFields d(MAP source_fvarTypeD vs))args ==>
   (st_mem S(source_callTarget S cval env phi(source_classPoint S data classLevels member)rho
     (source_callRow g (source_passReading q) (source_callCtor g(source_passReading q)k j) fvs ws row)prefix xs args)
    (source_fittedClassUnion S(LENGTH(source_readClasses (source_passReading q)))data classLevels params member) /\
    source_generatedBound S data member g (source_passReading q) prefix
    (source_callTarget S cval env phi(source_classPoint S data classLevels member)rho
     (source_callRow g (source_passReading q) (source_callCtor g(source_passReading q)k j) fvs ws row)prefix xs args)=
   spine_apps S(interp S cval env(source_readAt d(source_motVar g t))phi(source_consValues(APPEND prefix xs)rho))
    (APPEND iv[v])))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`source_bs_nP(source_passShape q)`,`np:num`;
    `source_classRecOf(source_readClasses(source_passReading q))gens`,`recOf:num->kname option`])
    (fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_SYNTAX))))SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_SYNTAX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `res:kexpr`
    (X_CHOOSE_THEN `ws:kexpr list`(X_CHOOSE_THEN `ihs:kexpr list` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL(List.map(vsubst[`source_bs_nP(source_passShape q)`,`np:num`;`res:kexpr`,`result:kexpr`])
    (fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_FIELD_FIT))))SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_FIELD_FIT) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  SUBGOAL_THEN `k<LENGTH(source_readClasses(source_passReading q))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_DECODED;FST;SND];ALL_TAC] THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;
    `q:source_block_pass`;`env:kenv`;`tys:kexpr list`;`g:source_class_gen`;`k:num`]SOURCE_PASS_CALL_CLASS_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`source_passReading q`,`rd:source_class_read`;`source_pureKnot mode anyFuel`,`r:source_calls`;
    `source_bs_nP(source_passShape q)`,`np:num`])
    (fst(strip_forall(concl SOURCE_PASS_CONTAINER_DECODED_CTOR_VALUE_RECORD))))SOURCE_PASS_CONTAINER_DECODED_CTOR_VALUE_RECORD) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `MEM(cv:constant_val,nf:num)
    (source_majorCtors(source_getDefault(source_genClasses g)(source_callClass(source_passReading q)k)source_defaultMajor))`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL;SOURCE_STORED_CLASS_MAJOR];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(source_callCtor g(source_passReading q)k j)
    (source_getDefault(source_genCtors g)(source_callClass(source_passReading q)k)[])` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GENERATED_CALL_CTOR_MEMBER THEN
    MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`env:kenv`;`source_passShape q`;`tys:kexpr list`;`(cv:constant_val,nf:num)`] THEN
    ASM_REWRITE_TAC[GSYM SOURCE_STORED_CLASS_MAJOR];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ty:kexpr`;`fvs:kexpr list`;`res:kexpr`;`ws:kexpr list`;`ihs:kexpr list`] THEN
  EVERY(List.init 9(fun _->CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC ORELSE ASM_MESON_TAC[];ALL_TAC])) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(source_ordinaryConclusion g(source_callClass(source_passReading q)k)
    (source_callCtor g(source_passReading q)k j)fvs res)<=
    LENGTH(source_genPrefix g)+source_ctorNumFields(source_callCtor g(source_passReading q)k j)+LENGTH(ihs:kexpr list)` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH(source_genPrefix g)+source_ctorNumFields(source_callCtor g(source_passReading q)k j)` THEN
    ASM_REWRITE_TAC[LE_ADD_LCANCEL;LE_ADD];ALL_TAC] THEN
  (fun goal->let args=List.map(vsubst[`source_callClass(source_passReading q)k`,`c:num`;
    `source_callCtor g(source_passReading q)k j`,`x:source_class_ctor`;`xs:V list`,`fields:V list`;
    `q:source_block_pass`,`pass:source_block_pass`;`(cv:constant_val,nf:num)`,`ca:constant_val#num`])
    (fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_GENERATED_TYPED_CALL))) in
   MP_TAC(SPECL args SOURCE_ANYFUEL_CONTAINER_GENERATED_TYPED_CALL)goal) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ADD_ASSOC;SOURCE_GRADEDTY]) THEN ASM_REWRITE_TAC[ADD_ASSOC] THEN ASM_MESON_TAC[];ASM_MESON_TAC[]]);;
let source_anyfuel_container_accepted_decoded_call_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_CALL",SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_CALL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_accepted_decoded_call_theorems;;
