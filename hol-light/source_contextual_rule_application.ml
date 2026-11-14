(* The actual constructor normalization supplies the exact original fields used
   by a checked ordinary rule. No replacement carrier or field-fit oracle. *)
open Con_leche;;
open Source_ordinary_rule_application;;
open Source_contextual_generated_fields;;
let SOURCE_CONTEXTUAL_ORDINARY_RULE_APPLICATION = prove
 (`!S cval phi ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st'
     rho extra canonical cfs crestResult xs p tys rd ms c out ps raw fs body d fvs result sigma base g rhs prefix baseRho.
   SetTheory S /\ source_callsSound S cval env phi r /\
   LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\ LENGTH extra=LENGTH holes /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ source_boundVariables(APPEND ds holes) /\
   GSat S cval env(source_variableContext(APPEND ds holes))phi(source_consValues extra rho) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') /\
   source_instPisWith(source_nestPhs(LENGTH ds))(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME canonical /\
   source_stripPis nf canonical=SOME(cfs,crestResult) /\
   (!name m. source_findIndex name names=SOME m ==>
    spine_apps S(interp S cval env(EConst name us)phi(source_consValues extra rho))
     (list_of_seq(\i. source_consValues extra rho(hi-1-i))(LENGTH ds))=
      source_consValues extra rho(hi-1-(LENGTH ds+m))) /\
   source_classCtorOf r env p tys rd ms c(cv,nf)=INR out /\
   LENGTH(source_majorArgs(source_getDefault ms c source_defaultMajor))=LENGTH ds /\
   source_targetCtorAt(source_getDefault ms c source_defaultMajor)cv=
    source_instantiateLevels(cv_lparams cv)us(cv_type cv) /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)
    (source_majorArgs(source_getDefault ms c source_defaultMajor)) /\
   source_stripPis(LENGTH ds)(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME(ps,raw) /\
   source_stripPis nf raw=SOME(fs,body) /\
   source_openPisAtFvars nf(source_ctorDeclared out)d=SOME(fvs,result) /\
   rho=source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi sigma)
      (source_majorArgs(source_getDefault ms c source_defaultMajor)))base /\
   d=LENGTH(source_genPrefix g) /\ sigma=source_consValues prefix baseRho /\
   source_ordinaryRuleMembership g c out rhs /\
   source_spineFit S cval env phi baseRho(source_readFields 0(source_genPrefix g))prefix /\
   source_spineFit S cval env phi(source_consValues extra rho)(source_readCtorFields hi nf closed)xs ==>
   st_mem S(spine_apps S(interp S cval env(source_readAt 0 rhs)phi baseRho)(APPEND prefix xs))
    (interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)
      (source_ordinaryConclusion g c out fvs result))phi(source_consValues xs(source_consValues prefix baseRho)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctorNumFields(out:source_class_ctor)=nf` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
     `ms:source_target_major list`;`c:num`;`(cv:constant_val,nf:num)`;`out:source_class_ctor`]SOURCE_CLASS_CTOR_FIELDS) THEN
    ASM_REWRITE_TAC[FST;SND] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:kexpr->num`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;`outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`;`rho:num->V`;`extra:V list`;`canonical:kexpr`;`cfs:kexpr list`;`crestResult:kexpr`;`xs:V list`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;`ms:source_target_major list`;`c:num`;`out:source_class_ctor`;`ps:kexpr list`;`raw:kexpr`;`fs:kexpr list`;`body:kexpr`;`d:num`;`fvs:kexpr list`;`result:kexpr`;`sigma:num->V`;`base:num->V`]SOURCE_CONTEXTUAL_GENERATED_FIELD_FIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MATCH_MP_TAC SOURCE_ORDINARY_RULE_APPLICATION THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_contextual_rule_application_theorems=[
 "SOURCE_CONTEXTUAL_ORDINARY_RULE_APPLICATION",SOURCE_CONTEXTUAL_ORDINARY_RULE_APPLICATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTEXTUAL RULE APPLICATION VERIFIED] %s\n%!" name)source_contextual_rule_application_theorems;;
