(* The current call is typed using only earlier fitted IHs. Inverting that
   actual motive application supplies its stored parameter/index fits. *)
open Con_leche;;
open Source_sequential_call_grading;;
open Source_graded_stored_call;;
let SOURCE_SEQUENTIAL_CALL_DEPTH = prove
 (`!x b fvs res S cval env phi rho fields vs args.
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)b=SOME(fvs,res) /\
   source_spineFit S cval env phi rho(source_readFields b(MAP source_fvarTypeD fvs))fields /\
   source_spineFit S cval env phi(source_consValues fields rho)
    (source_readFields(b+source_ctorNumFields x)(MAP source_fvarTypeD vs))args ==>
   LENGTH(fields:V list)=source_ctorNumFields x /\ LENGTH(args:V list)=LENGTH(vs:kexpr list)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`source_readFields b(MAP source_fvarTypeD fvs)`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`rho:num->V`;`fields:V list`]SOURCE_SPINE_FIT_LENGTH) THEN
  MP_TAC(ISPECL[`source_readFields(b+source_ctorNumFields x)(MAP source_fvarTypeD vs)`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues(fields:V list)rho`;`args:V list`]
    SOURCE_SPINE_FIT_LENGTH) THEN ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP] THEN
  ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH]);;
let SOURCE_SEQUENTIAL_CALL_STORED_FITS = prove
 (`!g c x ty fvs res ws ihs S cval env phi rho prefix fields prior l vs indices args s ifvs major D m cv caps.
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
   LENGTH indices=source_majorNumIndices(source_getDefault(source_genClasses g)t source_defaultMajor) /\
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
  MP_TAC(SPECL[`x:source_class_ctor`;`LENGTH(source_genPrefix g)`;`fvs:kexpr list`;`res:kexpr`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues(prefix:V list)rho`;
    `fields:V list`;`vs:kexpr list`;`args:V list`]SOURCE_SEQUENTIAL_CALL_DEPTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`ty:kexpr`;`fvs:kexpr list`;`res:kexpr`;
    `ws:kexpr list`;`ihs:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `source_consValues(prefix:V list)rho`;`fields:V list`;`prior:V list`;`l:num`;`vs:kexpr list`;`indices:kexpr list`;`args:V list`]
    SOURCE_SEQUENTIAL_CALL_BODY_GRADE) THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(LABEL_TAC "current_call_grade") THEN
  SUBGOAL_THEN `LENGTH(indices:kexpr list)=LENGTH(ifvs:kexpr list)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
      `LENGTH(source_genPrefix g)`;`ifvs:kexpr list`;`major:kexpr`]SOURCE_GEN_MAJOR_INDICES) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
    `s:num`;`ifvs:kexpr list`;`major:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`prefix:V list`;`APPEND(fields:V list)args`;`indices:kexpr list`;
    `mkAppN(source_getDefault fvs(FST(source_getDefault(source_ihRows x)l(0,(0,0))))(EBVar 0))vs`;
    `D:source_lfp_datum`;`m:num`;`cv:constant_val`;`caps:ind_caps`]SOURCE_GRADED_CALL_STORED_FITS) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_CONS_VALUES_APPEND;LENGTH_APPEND;GSYM ADD_ASSOC] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `LENGTH(indices:kexpr list)=LENGTH(ifvs:kexpr list)` THEN ASM_REWRITE_TAC[];
      USE_THEN "current_call_grade"(MATCH_ACCEPT_TAC o REWRITE_RULE[GSYM ADD_ASSOC])];
    DISCH_THEN MATCH_ACCEPT_TAC]);;
let source_sequential_stored_call_theorems=[
 "SOURCE_SEQUENTIAL_CALL_DEPTH",SOURCE_SEQUENTIAL_CALL_DEPTH;
 "SOURCE_SEQUENTIAL_CALL_STORED_FITS",SOURCE_SEQUENTIAL_CALL_STORED_FITS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SEQUENTIAL STORED CALL VERIFIED] %s\n%!" name)source_sequential_stored_call_theorems;;
