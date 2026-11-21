(* The accepted source checks produce the recursive index arity internally;
   sequential minor typing then supplies the complete stored call fits. *)
open Con_leche;;
open Source_split_pass_arity;;
open Source_ctor_inductive_reflect;;
open Source_sequential_stored_call;;
let SOURCE_ACCEPTED_SEQUENTIAL_CALL_STORED_FITS = prove
 (`!g c x ty fvs res ws ihs S cval env phi rho prefix fields prior l vs indices args s ifvs major D m cv caps
     r fe p isRec pass tys ca entry cs.
   let q=source_getDefault(source_ihRows x)l(0,(0,0)) in
   let t=FST(SND q) in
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
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)levels(\i. st_empty S)(source_lfpOwnParams D m)pv /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)levels(source_consValues pv(\i. st_empty S))
    (source_lfpIndices D m)iv /\
   st_mem S v(st_app S(source_lfpCarrier S D levels(source_consValues pv(\i. st_empty S))m)
    (source_tupW S(source_lfpIndexLevel D levels m)iv))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `cv_type cv=source_mkPis(source_lfpOwnParams D m)
    (source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv))) /\
    LENGTH(source_lfpOwnParams D m)=LENGTH(source_lfpParams D)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(indices:kexpr list)=source_majorNumIndices(source_getDefault(source_genClasses g)
    (FST(SND(source_getDefault(source_ihRows x)l(0,(0,0)))))source_defaultMajor)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`pass:source_block_pass`;`env:kenv`;
      `tys:kexpr list`;`source_genClasses g`;`c:num`;`ca:constant_val#num`;`entry:source_nest_ctor_nf`;`x:source_class_ctor`;
      `FST(source_getDefault(source_ihRows x)l(0,(0,0)))`;
      `FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
      `SND(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
      `LENGTH(source_genPrefix g)`;`fvs:kexpr list`;`res:kexpr`;`ws:kexpr list`;`cv:constant_val`;`caps:ind_caps`;
      `source_lfpOwnParams D m`;`source_lfpIndices D m`;`source_formerSort cv`;`cs:(constant_val#num)list`;
      `g:source_class_gen`;`LENGTH(source_genPrefix g)+source_ctorNumFields x`;`vs:kexpr list`;`indices:kexpr list`]
      SOURCE_SPLIT_PASS_RECURSIVE_IH_INDEX_COUNT) THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SOURCE_BLOCK_CTORS_INDUCTIVE_REFLECT THEN
    MAP_EVERY EXISTS_TAC[`source_passCtors pass`;`source_bs_nP(source_passShape pass)`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`ty:kexpr`;`fvs:kexpr list`;`res:kexpr`;
    `ws:kexpr list`;`ihs:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`prefix:V list`;`fields:V list`;`prior:V list`;`l:num`;`vs:kexpr list`;`indices:kexpr list`;`args:V list`;
    `s:num`;`ifvs:kexpr list`;`major:kexpr`;`D:source_lfp_datum`;`m:num`;`cv:constant_val`;`caps:ind_caps`]
    SOURCE_SEQUENTIAL_CALL_STORED_FITS) THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];DISCH_THEN MATCH_ACCEPT_TAC]);;
let source_accepted_sequential_call_theorems=[
 "SOURCE_ACCEPTED_SEQUENTIAL_CALL_STORED_FITS",SOURCE_ACCEPTED_SEQUENTIAL_CALL_STORED_FITS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED SEQUENTIAL CALL VERIFIED] %s\n%!" name)source_accepted_sequential_call_theorems;;
