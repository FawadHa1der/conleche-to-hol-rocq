(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_container_callee_metadata;;
open Source_anyfuel_prefix;;
open Source_container_generated_record;;
open Source_container_lfp_state;;
open Source_generated_call_callee;;
open Source_generated_call_data;;
open Source_generated_class_bounds;;
open Source_generated_stored_maps;;
open Source_nest_context;;

let SOURCE_ANYFUEL_CONTAINER_SELECTED_CLASS_METADATA = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys g k np.
   let rd=source_passReading q in let tag=k in let t=source_callClass rd k in
   let D=source_storedClassData blocks g rd tag in let m=source_storedClassMember blocks g rd tag in
   let major=source_getDefault(source_genClasses g)t source_defaultMajor in
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_classesNfs(source_pureKnot mode anyFuel)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   k<LENGTH(source_readClasses rd) /\ source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks ==>
   ?cv caps cs. Env_find env(source_majorInd major)=SOME(CIIndAll cv caps) /\
    source_targetCtorsOf(source_flattenEnv(source_passEnv q))(source_majorInd major)=SOME(LENGTH(source_lfpParams D),cs) /\
    source_majorNumParams major=LENGTH(source_lfpParams D) /\
    LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D) /\
    source_majorNumIndices major=LENGTH(source_lfpIndices D m) /\
    LENGTH(source_majorLevels major)=LENGTH(cv_lparams cv) /\
    source_getDefault(source_genFormerTys g)t(EBVar 0)=
     source_instantiateLevels(cv_lparams cv)(source_majorLevels major)(cv_type cv)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM(source_callClass(source_passReading q)k)(source_readClasses(source_passReading q))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CALL_CLASS;SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[MEM_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`source_passReading q`;`source_callClass(source_passReading q)k`]SOURCE_CALL_RECURSOR_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`source_callClass(source_passReading q)k`,`t:num`])
    (fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_SELECTED_CALLEE_METADATA))))SOURCE_ANYFUEL_CONTAINER_SELECTED_CALLEE_METADATA) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_STORED_CLASS_DATA;SOURCE_STORED_CLASS_MEMBER;SOURCE_STORED_CLASS_MAJOR]);;
let source_anyfuel_container_class_metadata_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_SELECTED_CLASS_METADATA",SOURCE_ANYFUEL_CONTAINER_SELECTED_CLASS_METADATA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_class_metadata_theorems;;
