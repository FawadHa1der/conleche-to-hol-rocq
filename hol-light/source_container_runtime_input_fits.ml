(* Accepted generated input fits are expressed at the exact runtime
   argument slices used by fireCheck, with no additional fit witnesses. *)
open Con_leche;;
open Source_container_recursor_exact_fits;;
open Source_runtime_input_slices;;

let SOURCE_CONTAINER_RUNTIME_INPUT_FITS = prove
 (`!S priorval priorBlocks cval env blocks current mode fe p isRec q tys g c np phi rho slot fvs major ty read args rp mI.
   let rd=source_passReading q in let tag=source_callRecursor rd c in
   let data=source_storedClassData blocks g rd in
   let levels=source_storedClassLevels blocks g rd phi in
   let params=source_storedClassParams S cval env phi rho in
   let member=source_storedClassMember blocks g rd in
   let D=data tag in let m=member tag in
   let prefix=MAP read(rule_take rp args) in
   let indices=MAP read(rule_drop rp(rule_take mI args)) in
   SetTheory S /\ EnvModel_pred S env cval /\
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_classesNfs(source_core mode)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   MEM c(source_readClasses rd) /\ source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_generationReady g /\ source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot /\ source_classGenRecTy g c=SOME ty /\
   GradedDenoted S cval env(source_readAt 0 ty)phi rho /\
   source_spineFit S cval env phi rho(source_recursorFields g fvs major)(MAP(read:kexpr->V)args) /\
   rp=LENGTH(source_genPrefix g) /\ mI=rp+LENGTH(fvs:kexpr list) ==>
   ?v. MAP(read:kexpr->V)args=APPEND prefix(APPEND indices[v]) /\
    LENGTH prefix=LENGTH(source_genPrefix g) /\ LENGTH indices=LENGTH fvs /\
    source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
    source_spineFit S cval env phi(source_consValues prefix rho)
      (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices /\
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(levels tag)
      (\i. st_empty S)(source_lfpParams D)
      (MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))
        (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))) /\
    source_lfpParamSat S D(levels tag)(params prefix g rd tag) /\
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(levels tag)
      (params prefix g rd tag)(source_lfpIndices D m)indices /\
    st_mem S v(st_app S(source_lfpCarrier S D(levels tag)(params prefix g rd tag)m)
      (source_tupW S(source_lfpIndexLevel D(levels tag)m)indices))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`MAP(read:kexpr->V)args`,`values:V list`])
    (fst(strip_forall(concl SOURCE_CONTAINER_RECURSOR_EXACT_FITS))))SOURCE_CONTAINER_RECURSOR_EXACT_FITS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `prefix:V list`(X_CHOOSE_THEN `indices:V list`(X_CHOOSE_THEN `v:V` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL[`args:kexpr list`;`read:kexpr->V`;`prefix:V list`;`indices:V list`;`v:V`;`rp:num`;`LENGTH(fvs:kexpr list)`]
    SOURCE_RULE_INPUT_SLICES) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  EXISTS_TAC `v:V` THEN
  REWRITE_TAC[ASSUME `mI=rp+LENGTH(fvs:kexpr list)`;
    ASSUME `MAP(read:kexpr->V)(rule_take rp args)=prefix`;
    ASSUME `MAP(read:kexpr->V)(rule_drop rp(rule_take(rp+LENGTH(fvs:kexpr list))args))=indices`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_container_runtime_input_fits_theorems=["SOURCE_CONTAINER_RUNTIME_INPUT_FITS",SOURCE_CONTAINER_RUNTIME_INPUT_FITS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED RUNTIME INPUT FITS VERIFIED] %s\n%!" name)source_container_runtime_input_fits_theorems;;
