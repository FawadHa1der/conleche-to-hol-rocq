(* The concrete stored class maps remove arbitrary per-call datum,
   level, parameter and member identifications from accepted call landing. *)
open Con_leche;;
open Source_accepted_call_landing;;
open Source_generated_stored_maps;;
open Source_accepted_sequential_call;;
open Source_generated_call_callee;;
open Source_container_call_records;;
open Source_stored_lfp_state;;
let SOURCE_CONTAINER_ACCEPTED_CALL_LANDING = prove
 (`!g c x ty fvs res ws ihs S cval env phi rho prefix fields prior l vs indices args s ifvs major cv caps
     r fe p isRec pass tys ca entry cs rd blocks.
   let q=source_getDefault(source_ihRows x)l(0,(0,0)) in
   let t=FST(SND q) in
   let tag=source_callRecursor rd t in
   let data=source_storedClassData blocks g rd in
   let classLevels=source_storedClassLevels blocks g rd phi in
   let params=source_storedClassParams S cval env phi rho prefix g rd in
   let member=source_storedClassMember blocks g rd in
   let D=data tag in let m=member tag in
   let d=LENGTH(source_genPrefix g)+source_ctorNumFields x in
   let base=source_consValues prefix rho in
   let target=source_consValues args(source_consValues fields base) in
   let iv=MAP(\a. interp S cval env(source_readAt(d+LENGTH vs)a)phi target)indices in
   let v=interp S cval env(source_readAt(d+LENGTH vs)(mkAppN(source_getDefault fvs(FST q)(EBVar 0))vs))phi target in
   let levels=Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)t source_defaultMajor)) in
   let pv=MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi base)
     (source_majorArgs(source_getDefault(source_genClasses g)t source_defaultMajor)) in
   source_consBlockCtors(source_bs_nP(source_passShape pass))(source_passCtors pass)(source_flattenEnv(source_passEnv pass))=env /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_checkBlockPass r fe p isRec=INR pass /\
   source_classesNfs r env(source_passShape pass)tys(source_passTable pass)(source_passClasses pass)=INR(source_genClasses g) /\
   MEM ca(source_majorCtors(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   MEM entry(FILTER(\e. source_nfCtor e=cv_name(FST ca))(source_majorNfs(source_getDefault(source_genClasses g)c source_defaultMajor))) /\
   source_classCtorOf r env(source_passShape pass)tys(source_passReading pass)(source_genClasses g)c ca=INR x /\
   source_nthOption(source_ctorKinds x)(FST q)=SOME(SourceFieldRecursive t(SND(SND q))) /\
   source_fvarRange(source_ctorWalked x)<=source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass) /\
   source_fvarRange(source_nfType entry)<=source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass) /\
   LENGTH(source_majorOpeners(source_getDefault(source_genClasses g)t source_defaultMajor))<=source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass) /\
   source_targetCtorsOf(source_flattenEnv(source_passEnv pass))(source_majorInd(source_getDefault(source_genClasses g)t source_defaultMajor))=SOME(LENGTH(source_lfpParams D),cs) /\
   source_majorNumParams(source_getDefault(source_genClasses g)t source_defaultMajor)=LENGTH(source_lfpParams D) /\
   MEM t(source_readClasses rd) /\
   source_lfpStoredRecords S env cval blocks /\
   (?A i. MEM A blocks /\ source_nthOption(source_lfpNames A)i=
    SOME(source_majorInd(source_getDefault(source_genClasses g)t source_defaultMajor))) /\
   Env_find env(source_majorInd(source_getDefault(source_genClasses g)t source_defaultMajor))=SOME(CIIndAll cv caps) /\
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
   source_spineFit S cval env phi(source_consValues fields base)(source_readFields d(MAP source_fvarTypeD vs))args /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])t=SOME s /\
   source_genMajor g t(LENGTH(source_genPrefix g))=SOME(ifvs,major) /\
   LENGTH(source_majorLevels(source_getDefault(source_genClasses g)t source_defaultMajor))=LENGTH(cv_lparams cv) /\
   source_getDefault(source_genFormerTys g)t(EBVar 0)=source_instantiateLevels(cv_lparams cv)
     (source_majorLevels(source_getDefault(source_genClasses g)t source_defaultMajor))(cv_type cv) /\
   LENGTH(source_majorArgs(source_getDefault(source_genClasses g)t source_defaultMajor))=LENGTH(source_lfpParams D) /\
   source_majorNumIndices(source_getDefault(source_genClasses g)t source_defaultMajor)=LENGTH(source_lfpIndices D m) ==>
   source_lfpParamSat S D(classLevels tag)(params tag) /\
   st_mem S(source_callTarget S cval env phi(source_classPoint S data classLevels member)rho
     (source_callRow g rd x fvs ws q)prefix fields args)
    (source_classUnion S(LENGTH(source_readClasses rd))data classLevels params member)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `g:source_class_gen`;`rd:source_class_read`;`FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
    `cv:constant_val`;`caps:ind_caps`]SOURCE_CONTAINER_CLASS_CALL_RECORD) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `prefix:V list`;`blocks:source_lfp_datum list`;`g:source_class_gen`;`rd:source_class_read`;
    `FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;`cv:constant_val`]SOURCE_STORED_CLASS_CALL_MAPS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      fst(dest_eq(concl th))=`cv_lparams cv`)) THEN
    MP_TAC(SPECL[`rd:source_class_read`;`FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`]
      SOURCE_CALL_RECURSOR_CLASS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_STORED_CLASS_DATA;SOURCE_STORED_CLASS_MAJOR];ALL_TAC] THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  (fun goal ->
    let vars,_=strip_forall(concl SOURCE_ACCEPTED_SEQUENTIAL_CALL_STORED_FITS) in
    let replacements=[
      "data",`source_storedClassData blocks g rd`;
      "classLevels",`source_storedClassLevels blocks g rd phi`;
      "params",`source_storedClassParams S cval env phi rho prefix g rd`;
      "member",`source_storedClassMember blocks g rd`;
      "D",`source_storedClassData blocks g rd(source_callRecursor rd(FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))))`;
      "m",`source_storedClassMember blocks g rd(source_callRecursor rd(FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))))`] in
    let terms=List.map(fun v->try List.assoc(fst(dest_var v))replacements with Not_found->v)vars in
    MP_TAC(SPECL terms SOURCE_ACCEPTED_SEQUENTIAL_CALL_STORED_FITS)goal) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `prefix:V list`;`blocks:source_lfp_datum list`;`g:source_class_gen`;`rd:source_class_read`;
    `FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;`cv:constant_val`;`caps:ind_caps`]
    SOURCE_CONTAINER_CLASS_CALL_PARAM_SAT) THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  (fun goal ->
    let vars,_=strip_forall(concl SOURCE_ACCEPTED_SEQUENTIAL_CALL_LANDING) in
    let replacements=[
      "data",`source_storedClassData blocks g rd`;
      "classLevels",`source_storedClassLevels blocks g rd phi`;
      "params",`source_storedClassParams S cval env phi rho prefix g rd`;
      "member",`source_storedClassMember blocks g rd`;
      "D",`source_storedClassData blocks g rd(source_callRecursor rd(FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))))`;
      "m",`source_storedClassMember blocks g rd(source_callRecursor rd(FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))))`] in
    let terms=List.map(fun v->try List.assoc(fst(dest_var v))replacements with Not_found->v)vars in
    MP_TAC(SPECL terms SOURCE_ACCEPTED_SEQUENTIAL_CALL_LANDING)goal) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD]);;
let source_container_call_landing_theorems=[
 "SOURCE_CONTAINER_ACCEPTED_CALL_LANDING",SOURCE_CONTAINER_ACCEPTED_CALL_LANDING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONCRETE CALL LANDING VERIFIED] %s\n%!" name)source_container_call_landing_theorems;;
