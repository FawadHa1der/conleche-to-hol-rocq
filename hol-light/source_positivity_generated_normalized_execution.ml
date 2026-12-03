(* Candidate telescope typing and exact classified record membership select
   the normalized field at the emitted rule opening, with executed K.53. *)
open Con_leche;;
open Source_class_generated_k53_execution;;
open Source_positivity_fitted_telescope_frames;;
open Source_generated_normalized_domains;;
open Source_class_fields;;
open Source_nest_fields;;
open Source_nest_records;;
open Source_block_telescope;;
let SOURCE_POS_GENERATED_NORMALIZED_EXECUTION = prove
 (`!S cval normalEnv phi rho values r env ctx prog hi nf crest ks nds body roots
    p tys rd ms c cv out j t k b ys result us ds.
   SetTheory S /\ source_callsSound S cval normalEnv phi r /\
   source_posDeriv r normalEnv ctx(SourcePosTele prog hi nf 0 crest ks nds body)roots /\
   source_framedTypeAt S cval normalEnv phi rho hi crest /\
   source_spineFit S cval normalEnv phi rho(source_readFields hi nds)values /\
   source_classCtorOf r env p tys rd ms c(cv,nf)=INR out /\
   source_nthOption(source_ctorKinds out)j=SOME(SourceFieldRecursive t k) /\
   MEM(source_nestCtorNf ctx prog hi us ds cv nds body)
    (FILTER(\e. source_nfCtor e=cv_name cv)(source_majorNfs(source_getDefault ms c source_defaultMajor))) /\
   source_openPisAtFvars(source_ctorNumFields out)(source_ctorDeclared out)b=SOME(ys,result) /\
   source_fvarRange(source_ctorWalked out)<=source_bs_nP p+source_blockK p /\
   source_fvarRange(source_nfType(source_nestCtorNf ctx prog hi us ds cv nds body))<=source_bs_nP p+source_blockK p /\
   LENGTH(source_majorOpeners(source_getDefault ms t source_defaultMajor))<=source_bs_nP p+source_blockK p /\
   (!q h. source_nestHoleImg ctx prog q=SOME h ==> source_bvarBound h=0) ==>
   ?ws tele leaf es field nd.
    source_targetPiDomsWith ys(source_ctorWalked out)=SOME ws /\
    source_stripPis k(source_getDefault ws j(EBVar 0))=SOME(tele,leaf) /\
    source_classLeafAt(source_getDefault ms t source_defaultMajor)leaf /\
    source_targetPiDomsWith ys(source_nfType(source_nestCtorNf ctx prog hi us ds cv nds body))=SOME es /\
    source_nthOption es j=SOME field /\ source_nthOption nds j=SOME nd /\
    source_targetK53 r env p tys(source_getDefault ms t source_defaultMajor)tele leaf field=INR T /\
    source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars
     (source_fieldOpenImages(source_nestHoleImg ctx prog)hi b)nd)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`normalEnv:kenv`;`phi:kname->num`;`r:source_calls`;
   `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`hi:num`;`nf:num`;`crest:kexpr`;`ks:source_nest_kind list`;
   `nds:kexpr list`;`body:kexpr`;`roots:source_pos_tree list`;`rho:num->V`;`values:V list`]SOURCE_POS_FITTED_TELE_FRAMES) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `source_ctorNumFields out=nf /\ LENGTH(source_ctorKinds out)=nf` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
     `ms:source_target_major list`;`c:num`;`(cv:constant_val,nf:num)`;`out:source_class_ctor`]SOURCE_CLASS_CTOR_FIELDS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;SIMP_TAC[SND]];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(nds:kexpr list)j=SOME(EL j nds)` ASSUME_TAC THENL
   [SUBGOAL_THEN `j<LENGTH(nds:kexpr list)` ASSUME_TAC THENL
     [MP_TAC(REWRITE_RULE[SOURCE_NTH_OPTION_RUN](ASSUME
       `source_nthOption(source_ctorKinds out)j=SOME(SourceFieldRecursive t k)`)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ASM_REWRITE_TAC[SOURCE_NTH_OPTION]];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
   `ms:source_target_major list`;`c:num`;`(cv:constant_val,nf:num)`;`out:source_class_ctor`;`j:num`;`t:num`;`k:num`;
   `source_nestCtorNf ctx prog hi us ds cv nds body`;`b:num`;`ys:kexpr list`;`result:kexpr`]SOURCE_CLASS_GENERATED_K53_EXECUTION) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;FST] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ws:kexpr list`(X_CHOOSE_THEN `tele:kexpr list`(X_CHOOSE_THEN `leaf:kexpr`
   (X_CHOOSE_THEN `es:kexpr list`(X_CHOOSE_THEN `field:kexpr` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars
    (source_fieldOpenImages(source_nestHoleImg ctx prog)hi b)(EL j nds))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`nds:kexpr list`;`source_nestHoleImg ctx prog`;`hi:num`;`b:num`;`body:kexpr`;
     `source_ctorDeclared out`;`ys:kexpr list`;`result:kexpr`;`es:kexpr list`;`j:num`;`EL j(nds:kexpr list)`;`field:kexpr`]
     SOURCE_GENERATED_NORMALIZED_FIELD) THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [REWRITE_TAC[ASSUME `LENGTH(nds:kexpr list)=nf`;GSYM(ASSUME `source_ctorNumFields out=nf`)] THEN FIRST_ASSUM ACCEPT_TAC;
        ACCEPT_TAC(REWRITE_RULE[SOURCE_NEST_CTOR_NF;SOURCE_NFTYPE]
         (ASSUME `source_targetPiDomsWith ys(source_nfType(source_nestCtorNf ctx prog hi us ds cv nds body))=SOME es`))];
      DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ws:kexpr list`;`tele:kexpr list`;`leaf:kexpr`;`es:kexpr list`;`field:kexpr`;`EL j(nds:kexpr list)`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_generated_normalized_execution_theorems=["SOURCE_POS_GENERATED_NORMALIZED_EXECUTION",SOURCE_POS_GENERATED_NORMALIZED_EXECUTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY GENERATED NORMALIZED EXECUTION VERIFIED] %s\n%!" name)source_positivity_generated_normalized_execution_theorems;;
