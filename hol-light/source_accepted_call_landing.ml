(* Accepted source normalization and the actual generated minor prove
   that the current recursive call belongs to the concrete class graph.
   Stored fits, call grading and leaf arity are derived internally. *)
open Con_leche;;
open Source_accepted_sequential_call;;
open Source_stored_call_landing;;
let SOURCE_ACCEPTED_SEQUENTIAL_CALL_LANDING = prove
 (`!g c x ty fvs res ws ihs S cval env phi rho prefix fields prior l vs indices args s ifvs major D m cv caps
     r fe p isRec pass tys ca entry cs data classLevels params member rd.
   let q=source_getDefault(source_ihRows x)l(0,(0,0)) in
   let t=FST(SND q) in
   let tag=source_callRecursor rd t in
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
   data tag=D /\ classLevels tag=levels /\ params tag=source_consValues pv(\i. st_empty S) /\ member tag=m /\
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
   source_lfpFormerEntry D env m(source_majorInd(source_getDefault(source_genClasses g)t source_defaultMajor))cv caps /\
   source_lfpFormerValues S D env cval /\
   source_nthOption(source_lfpNames D)m=SOME(source_majorInd(source_getDefault(source_genClasses g)t source_defaultMajor)) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH(source_majorLevels(source_getDefault(source_genClasses g)t source_defaultMajor))=LENGTH(cv_lparams cv) /\
   source_getDefault(source_genFormerTys g)t(EBVar 0)=source_instantiateLevels(cv_lparams cv)
     (source_majorLevels(source_getDefault(source_genClasses g)t source_defaultMajor))(cv_type cv) /\
   LENGTH(source_majorArgs(source_getDefault(source_genClasses g)t source_defaultMajor))=LENGTH(source_lfpParams D) /\
   source_majorNumIndices(source_getDefault(source_genClasses g)t source_defaultMajor)=LENGTH(source_lfpIndices D m) ==>
   st_mem S(source_callTarget S cval env phi(source_classPoint S data classLevels member)rho
     (source_callRow g rd x fvs ws q)prefix fields args)
    (source_classUnion S(LENGTH(source_readClasses rd))data classLevels params member)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`ty:kexpr`;`fvs:kexpr list`;`res:kexpr`;
    `ws:kexpr list`;`ihs:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`prefix:V list`;`fields:V list`;`prior:V list`;`l:num`;`vs:kexpr list`;`indices:kexpr list`;`args:V list`;
    `s:num`;`ifvs:kexpr list`;`major:kexpr`;`D:source_lfp_datum`;`m:num`;`cv:constant_val`;`caps:ind_caps`;
    `r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`pass:source_block_pass`;
    `tys:kexpr list`;`ca:constant_val#num`;`entry:source_nest_ctor_nf`;`cs:(constant_val#num)list`]
    SOURCE_ACCEPTED_SEQUENTIAL_CALL_STORED_FITS) THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`data:num->source_lfp_datum`;`classLevels:num->kname->num`;`params:num->num->V`;`member:num->num`;
    `g:source_class_gen`;`rd:source_class_read`;`x:source_class_ctor`;`fvs:kexpr list`;`ws:kexpr list`;
    `source_getDefault(source_ihRows x)l(0,(0,0))`;`vs:kexpr list`;`indices:kexpr list`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`;`fields:V list`;`args:V list`;
    `D:source_lfp_datum`;`m:num`;
    `Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)
      (FST(SND(source_getDefault(source_ihRows x)l(0,(0,0)))))source_defaultMajor))`;
    `source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))
      (source_majorArgs(source_getDefault(source_genClasses g)(FST(SND(source_getDefault(source_ihRows x)l(0,(0,0)))))source_defaultMajor)))
      (\i:num. st_empty S)`]SOURCE_STORED_CALL_ROW_LANDING) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_CALL_VALUATION;SOURCE_CONS_VALUES_APPEND]);;
let source_accepted_call_landing_theorems=[
 "SOURCE_ACCEPTED_SEQUENTIAL_CALL_LANDING",SOURCE_ACCEPTED_SEQUENTIAL_CALL_LANDING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED CALL LANDING VERIFIED] %s\n%!" name)source_accepted_call_landing_theorems;;
