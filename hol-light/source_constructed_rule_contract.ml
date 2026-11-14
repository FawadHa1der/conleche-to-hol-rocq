(* The recorded constructor assignment, rather than an assumed constructor
   equation, changes the actual stored RHS codomain to the graded injection. *)
open Con_leche;;
open Source_constructor_application;;
open Source_ordinary_rule_contract;;
let SOURCE_CONSTRUCTED_STORED_RULE_CONTRACT = prove
 (`!S frozenValues frozenEnv next formerEnv ctx iws p outs cv nf j m closed
     cval env g c s x rhs fvs ret phi rho prefix fields values us.
   SetTheory S /\ source_generationReady g /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_ordinaryRuleMembership g c x rhs /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,ret) /\
   cval=source_recordedCtorReadings S frozenValues frozenEnv next formerEnv ctx iws p outs /\
   env=source_consSumCtors(source_bs_nP p)(source_allCtors p)formerEnv /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\ MEM(cv,nf)(source_allCtors p) /\
   source_find(\e:constant_val#num#num#num#kexpr. FST e=cv)(source_recordedCtorEntries p outs)=SOME(cv,m,j,nf,closed) /\
   source_ctorVal x=cv /\
   us=source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor) /\
   values=MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))
      (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   source_spineFit S next formerEnv(Level_substFn phi(cv_lparams cv)us)(\i. st_empty S)
      (source_formerParameters(source_ctxNumParams ctx)cv)values /\
   source_spineFit S frozenValues frozenEnv(Level_substFn phi(cv_lparams cv)us)
      (source_recordedCarrierFrame S frozenValues frozenEnv(Level_substFn phi(cv_lparams cv)us)ctx(\i. st_empty S)values iws p outs)
      (source_readCtorFields(source_hiAt ctx 0)nf closed)fields /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_spineFit S cval env phi(source_consValues prefix rho)
      (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))fields ==>
   st_mem S(spine_apps S(interp S cval env(source_readAt 0 rhs)phi rho)(APPEND prefix fields))
    (st_app S(spine_apps S(interp S cval env(source_readAt(LENGTH(source_genPrefix g))(source_motVar g c))phi(source_consValues prefix rho))
      (MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)a)
        phi(source_consValues fields(source_consValues prefix rho)))
       (source_drop(source_majorNumParams(source_getDefault(source_genClasses g)c source_defaultMajor))(getAppArgs ret))))
     (source_injection S(Level_eval(Level_substFn phi(cv_lparams cv)us)(source_ctxSort ctx))j fields))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`frozenValues:kname->(kname->num)->V`;`frozenEnv:kenv`;`next:kname->(kname->num)->V`;
   `formerEnv:kenv`;`ctx:source_nest_ctx`;`iws:(kname->num)->num->num`;`p:source_block_shape`;
   `outs:((source_nest_kind list#kexpr)list)list`;`cv:constant_val`;`nf:num`;`j:num`;`m:num`;`closed:kexpr`;
   `phi:kname->num`;`us:klevel list`;`values:V list`;`fields:V list`]SOURCE_INSTALLED_CTOR_FIT_APPLICATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`s:num`;`x:source_class_ctor`;`rhs:kexpr`;`fvs:kexpr list`;`ret:kexpr`;
   `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`;`fields:V list`]
    SOURCE_READY_STORED_RULE_CONTRACT) THEN ASM_REWRITE_TAC[]);;
let source_constructed_rule_contract_theorems=[
 "SOURCE_CONSTRUCTED_STORED_RULE_CONTRACT",SOURCE_CONSTRUCTED_STORED_RULE_CONTRACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONSTRUCTED RULE CONTRACT VERIFIED] %s\n%!" name)source_constructed_rule_contract_theorems;;
