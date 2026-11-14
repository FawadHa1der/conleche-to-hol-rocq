(* Actual own/outside class selection supplies the exact universe instance.
   The checked RHS codomain uses retained normalized indices at that instance. *)
open Con_leche;;
open Source_instance_contextual_fields;;
open Source_instance_contextual_indices;;
open Source_ordinary_rule_contract;;
let SOURCE_TARGET_CTOR_INSTANCE = prove
 (`!m cv. source_targetCtorAt m cv=source_instantiateLevels(cv_lparams cv)
   (match source_majorMember m with SOME own -> MAP LParam(cv_lparams cv) | NONE -> source_majorLevels m)(cv_type cv)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TARGET_CTOR_AT] THEN
  STRUCT_CASES_TAC(ISPEC `source_majorMember m`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_INSTANTIATE_SELF]);;
let SOURCE_INSTANCE_NORMALIZED_RULE_CONTRACT = prove
 (`!support name ni ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st'
     m extra xs S cval phi rho p tys rd c out d fvs ret sigma base g rhs prefix baseRho s.
   LENGTH us=LENGTH(cv_lparams cv) /\
   source_ctorReturnChecked support name(cv_lparams cv)(LENGTH ds)ni cv nf /\
   SetTheory S /\ source_callsSound S cval env phi r /\
   GSat S cval env(source_variableContext(APPEND ds holes))phi(source_consValues extra rho) /\
   source_whnfFrames r env /\ LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\ LENGTH extra=LENGTH holes /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ source_boundVariables(APPEND ds holes) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') /\
   source_findIndex name names=SOME m /\
   (!c i. source_findIndex c names=SOME i ==>
    spine_apps S(interp S cval env(EConst c us)phi(source_consValues extra rho))
     (list_of_seq(\j. source_consValues extra rho(hi-1-j))(LENGTH ds))=
       source_consValues extra rho(hi-1-(LENGTH ds+i))) /\
   source_classCtorOf r env p tys rd(source_genClasses g)c(cv,nf)=INR out /\
   LENGTH(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH ds /\
   source_majorNumParams(source_getDefault(source_genClasses g)c source_defaultMajor)=LENGTH ds /\
   us=(match source_majorMember(source_getDefault(source_genClasses g)c source_defaultMajor) with
     SOME own -> MAP LParam(cv_lparams cv) | NONE -> source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   source_openPisAtFvars nf(source_ctorDeclared out)d=SOME(fvs,ret) /\
   rho=source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi sigma)
     (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))base /\
   d=LENGTH(source_genPrefix g) /\ sigma=source_consValues prefix baseRho /\
   source_generationReady g /\ source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_ordinaryRuleMembership g c out rhs /\
   source_spineFit S cval env phi baseRho(source_readFields 0(source_genPrefix g))prefix /\
   source_spineFit S cval env phi(source_consValues extra rho)(source_readCtorFields hi nf closed)xs ==>
   st_mem S(spine_apps S(interp S cval env(source_readAt 0 rhs)phi baseRho)(APPEND prefix xs))
    (st_app S(spine_apps S(interp S cval env(source_readAt d(source_motVar g c))phi sigma)
      (MAP(\a. interp S cval env a phi(source_consValues xs(source_consValues extra rho)))(source_readCtorResults hi nf closed)))
     (spine_apps S(source_projectionHead S cval env phi(cv_name cv)
       (source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
      (APPEND(MAP(\a. interp S cval env(source_readAt d a)phi sigma)
        (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))xs)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_targetCtorAt(source_getDefault(source_genClasses g)c source_defaultMajor)cv=source_instantiateLevels(cv_lparams cv)us(cv_type cv)`
   ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_getDefault(source_genClasses g)c source_defaultMajor`;`cv:constant_val`]SOURCE_TARGET_CTOR_INSTANCE) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)
    (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`c:num`]SOURCE_READY_CLASS_ARGUMENT_BOUNDS) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`support:kenv`;`name:kname`;`ni:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:kexpr->num`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;`outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`;`rho:num->V`;`extra:V list`;`xs:V list`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;`source_genClasses g:source_target_major list`;`c:num`;`out:source_class_ctor`;`d:num`;`fvs:kexpr list`;`ret:kexpr`;`sigma:num->V`;`base:num->V`]SOURCE_INSTANCE_CONTEXTUAL_GENERATED_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
   `source_genClasses g`;`c:num`;`(cv:constant_val,nf:num)`;`out:source_class_ctor`]SOURCE_CLASS_CTOR_FIELDS) THEN
  ASM_REWRITE_TAC[FST;SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=nf` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(xs:V list)=nf` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_readFields d(MAP source_fvarTypeD fvs)`;`S:st_ops`;`cval:kname->(kname->num)->V`;
     `env:kenv`;`phi:kname->num`;`sigma:num->V`;`xs:V list`]SOURCE_SPINE_FIT_LENGTH) THEN
    ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP];ALL_TAC] THEN
  MP_TAC(SPECL[`support:kenv`;`name:kname`;`ni:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:kexpr->num`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;`outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`;`m:num`;`extra:V list`;`xs:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`rho:num->V`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;`source_genClasses g:source_target_major list`;`c:num`;`out:source_class_ctor`;`d:num`;`fvs:kexpr list`;`ret:kexpr`;`sigma:num->V`;`base:num->V`]SOURCE_INSTANCE_CONTEXTUAL_GENERATED_INDICES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`s:num`;`out:source_class_ctor`;`rhs:kexpr`;`fvs:kexpr list`;`ret:kexpr`;
   `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`baseRho:num->V`;`prefix:V list`;`xs:V list`]
    SOURCE_READY_STORED_RULE_CONTRACT) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_instance_normalized_contract_theorems=[
 "SOURCE_TARGET_CTOR_INSTANCE",SOURCE_TARGET_CTOR_INSTANCE;
 "SOURCE_INSTANCE_NORMALIZED_RULE_CONTRACT",SOURCE_INSTANCE_NORMALIZED_RULE_CONTRACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INSTANCE NORMALIZED CONTRACT VERIFIED] %s\n%!" name)source_instance_normalized_contract_theorems;;
