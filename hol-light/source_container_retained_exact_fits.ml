(* Actual historical dispatch recovers exact original-model prefix,
   index and carrier fits. The prior checker service is an explicit
   environment induction hypothesis; no primitive-only state is required. *)
open Con_leche;;
open Source_retained_rec_iota_input;;
open Graded_kernel;;
open Source_checked_recursor_signature;;
open Source_container_runtime_input_fits;;
open Source_selected_motive_run;;

let SOURCE_CONTAINER_RETAINED_EXACT_FITS = prove
 (`!S priorval priorBlocks cval env blocks current mode fe p isRec q tys g np incoming gens rows recOf envR nested block find
     j row phi rho us calls d e result runtimeVal runtimeEnv.
   let rd=source_passReading q in let shape=source_passShape q in
   let next=runtimeVal in
   let out=runtimeEnv in
   let psi=Level_substFn phi(source_recCommonLps shape)us in
   let prefix=MAP(\a. interp S next out(source_readAt d a)phi rho)(rule_take(source_rulePrefixAt shape j)(getAppArgs e)) in
   let indices=MAP(\a. interp S next out(source_readAt d a)phi rho)
     (rule_drop(source_rulePrefixAt shape j)(rule_take(source_majorIdxAt shape j)(getAppArgs e))) in
   SetTheory S /\ GradedEnvModel S env cval /\ source_verifiedChecks mode /\
   (!psi. source_callsSound S cval env psi(source_core mode)) /\
   source_retainedNames(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find shape 0 rows env)runtimeVal runtimeEnv /\
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_classesNfs(source_core mode)env shape tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_generationReady g /\ source_genSlots g=source_readSlots rd /\
   source_classRecTysOk(source_core mode)env g(source_blockK shape)(source_bs_recs shape)incoming(source_readClasses rd)=INR gens /\
   source_classRecsRulesOk(source_core mode)env envR g recOf gens(source_readClasses rd)=INR rows /\
   source_genRecCheck(source_core mode)env shape nested(source_passParams q)(source_passTable q)rd(source_passClasses q)(source_passFormers q)block=INR rows /\
   source_nthOption rows j=SOME row /\ getAppFn e=EConst(cv_name(FST row))us /\
   source_runIota mode calls out d e=INR(SOME result) /\
   GradedDenoted S next out(source_readAt d e)phi rho /\ ~(interp S next out(source_readAt d e)phi rho=st_pt S) ==>
   ?c fvs major slot v. source_nthOption(source_readClasses rd)j=SOME c /\ MEM c(source_readClasses rd) /\
    cv_lparams(FST row)=source_recCommonLps shape /\
    source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
    source_classGenRecTy g c=SOME(cv_type(FST row)) /\
    source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot /\
    source_rulePrefixAt shape j=LENGTH(source_genPrefix g) /\
    source_majorIdxAt shape j=LENGTH(source_genPrefix g)+LENGTH fvs /\
    GradedDenoted S cval env(source_readAt 0(cv_type(FST row)))psi(\i. st_empty S) /\
    MAP(\a. interp S next out(source_readAt d a)phi rho)(getAppArgs e)=APPEND prefix(APPEND indices[v]) /\
    LENGTH prefix=LENGTH(source_genPrefix g) /\ LENGTH indices=LENGTH fvs /\
    source_spineFit S cval env psi(\i. st_empty S)(source_readFields 0(source_genPrefix g))prefix /\
    source_spineFit S cval env psi(source_consValues prefix(\i. st_empty S))
      (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices /\
    (let tag=source_callRecursor rd c in
     let D=source_storedClassData blocks g rd tag in let m=source_storedClassMember blocks g rd tag in
     let level=source_storedClassLevels blocks g rd psi tag in
     let frame=source_storedClassParams S cval env psi(\i. st_empty S)prefix g rd tag in
     source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)level(\i. st_empty S)(source_lfpParams D)
       (MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)psi(source_consValues prefix(\i. st_empty S)))
         (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))) /\
     source_lfpParamSat S D level frame /\
     source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)level frame(source_lfpIndices D m)indices /\
     st_mem S v(st_app S(source_lfpCarrier S D level frame m)(source_tupW S(source_lfpIndexLevel D level m)indices)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`source_core mode`,`r:source_calls`;
    `source_passShape q`,`p:source_block_shape`;`source_passReading q`,`rd:source_class_read`;
    `source_passParams q`,`params:kexpr list`;`source_passTable q`,`tbl:source_nest_ctor_nf list`;
    `source_passClasses q`,`ms:source_target_major list`;`source_passFormers q`,`cvs:constant_val list`;
    `row:constant_val#source_target_major#kexpr list`,`q:constant_val#source_target_major#kexpr list`])
    (fst(strip_forall(concl SOURCE_RETAINED_REC_IOTA_INPUT))))SOURCE_RETAINED_REC_IOTA_INPUT) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_callsSound S cval env(Level_substFn phi(source_recCommonLps(source_passShape q))us)(source_core mode) /\
    EnvModel_pred S env cval` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GEM_LEGACY];ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`source_core mode`,`r:source_calls`;
    `source_passShape q`,`p:source_block_shape`;`source_passReading q`,`rd:source_class_read`;
    `source_passParams q`,`params:kexpr list`;`source_passTable q`,`tbl:source_nest_ctor_nf list`;
    `source_passClasses q`,`ms:source_target_major list`;`source_passFormers q`,`cvs:constant_val list`;
    `row:constant_val#source_target_major#kexpr list`,`q:constant_val#source_target_major#kexpr list`;
    `Level_substFn phi(source_recCommonLps(source_passShape q))us`,`phi:kname->num`;`\i:num. st_empty S`,`rho:num->V`])
    (fst(strip_forall(concl SOURCE_CHECKED_RECURSOR_SIGNATURE))))SOURCE_CHECKED_RECURSOR_SIGNATURE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `?slot. source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot`
    (X_CHOOSE_TAC `slot:num`) THENL
   [MATCH_MP_TAC SOURCE_PASS_SELECTED_MOTIVE THEN MAP_EVERY EXISTS_TAC
     [`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[
    `Level_substFn phi(source_recCommonLps(source_passShape q))us`,`phi:kname->num`;`\i:num. st_empty S`,`rho:num->V`;
    `cv_type(FST(row:constant_val#source_target_major#kexpr list))`,`ty:kexpr`;
    `\a. interp S(runtimeVal)
      (runtimeEnv)(source_readAt d a)phi rho`,`read:kexpr->V`;
    `getAppArgs e`,`args:kexpr list`;`source_rulePrefixAt(source_passShape q)j`,`rp:num`;
    `source_majorIdxAt(source_passShape q)j`,`mI:num`])
    (fst(strip_forall(concl SOURCE_CONTAINER_RUNTIME_INPUT_FITS))))SOURCE_CONTAINER_RUNTIME_INPUT_FITS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:V` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC[`c:num`;`fvs:kexpr list`;`major:kexpr`;`slot:num`;`v:V`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_container_retained_exact_fits_theorems=["SOURCE_CONTAINER_RETAINED_EXACT_FITS",SOURCE_CONTAINER_RETAINED_EXACT_FITS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RETAINED REC IOTA EXACT FITS VERIFIED] %s\n%!" name)source_container_retained_exact_fits_theorems;;
