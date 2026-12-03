(* The actual classified normalized record and emitted argument execution
   recover a genuine typed positivity leaf at its original candidate frame. *)
open Con_leche;;
open Source_positivity_generated_normalized_execution;;
open Source_positivity_executed_field_leaf;;
open Source_class_fields;;
open Source_block_telescope;;
open Source_hole_spines;;
open Source_hole_telescope;;
let SOURCE_POS_CLASSIFIED_TYPED_LEAF = prove
 (`!S cval normalEnv phi rho values r env ctx prog hi nf crest ks nds body roots
    p tys rd ms c cv out j t k fd ys result us ds ws args vs last target reference.
   SetTheory S /\ source_callsSound S cval normalEnv phi r /\ source_whnfFrames r normalEnv /\
   source_posDeriv r normalEnv ctx(SourcePosTele prog hi nf 0 crest ks nds body)roots /\
   source_framedTypeAt S cval normalEnv phi rho hi crest /\
   source_spineFit S cval normalEnv phi rho(source_readFields hi nds)values /\
   source_classCtorOf r env p tys rd ms c(cv,nf)=INR out /\
   source_nthOption(source_ctorKinds out)j=SOME(SourceFieldRecursive t k) /\
   MEM(source_nestCtorNf ctx prog hi us ds cv nds body)
    (FILTER(\e. source_nfCtor e=cv_name cv)(source_majorNfs(source_getDefault ms c source_defaultMajor))) /\
   source_openPisAtFvars(source_ctorNumFields out)(source_ctorDeclared out)fd=SOME(ys,result) /\
   source_targetPiDomsWith ys(source_ctorWalked out)=SOME ws /\
   source_fvarRange(source_ctorWalked out)<=source_bs_nP p+source_blockK p /\
   source_fvarRange(source_nfType(source_nestCtorNf ctx prog hi us ds cv nds body))<=source_bs_nP p+source_blockK p /\
   LENGTH(source_majorOpeners(source_getDefault ms t source_defaultMajor))<=source_bs_nP p+source_blockK p /\
   (!q h. source_nestHoleImg ctx prog q=SOME h ==> source_bvarBound h=0) /\
   hi=source_hiAt ctx(LENGTH prog) /\ source_nestStackClosed prog /\ source_nestStackRange ctx prog /\
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   source_ctxNumParams ctx<=fd /\ source_memberNames p=source_ctxNames ctx /\
   reference=source_readbackFrame S cval normalEnv phi(source_nestHoleImg ctx prog)hi fd target /\
   source_agreeOff(source_closedHoles hi(source_ctxNumParams ctx)hi)reference rho /\
   source_openPisAtFvars k(source_getDefault ws j(EBVar 0))(fd+LENGTH(values:V list))=SOME(vs,last) /\
   source_spineFit S cval normalEnv phi(source_consValues values target)
    (source_readFields(fd+LENGTH values)(MAP source_fvarTypeD vs))args ==>
   ?nd raw leaf.
    source_nthOption nds j=SOME nd /\
    source_posOpenedPath r normalEnv ctx prog(hi+j)raw nd k leaf /\
    source_posScopedPath ctx prog(hi+j)nd((hi+j)+k)leaf /\
    source_posFieldLeaf ctx prog leaf roots /\
    source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
    source_framedTypeAt S cval normalEnv phi
     (source_consValues args(source_consValues(source_take j values)rho))((hi+j)+k)leaf /\
    st_mem S(spine_apps S(EL j values)args)
     (interp S cval normalEnv(source_readAt((hi+j)+k)leaf)phi
      (source_consValues args(source_consValues(source_take j values)rho)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`normalEnv:kenv`;`phi:kname->num`;`rho:num->V`;
   `values:V list`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`hi:num`;`nf:num`;
   `crest:kexpr`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`roots:source_pos_tree list`;
   `p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;`ms:source_target_major list`;`c:num`;
   `cv:constant_val`;`out:source_class_ctor`;`j:num`;`t:num`;`k:num`;`fd:num`;`ys:kexpr list`;`result:kexpr`;
   `us:klevel list`;`ds:kexpr list`]SOURCE_POS_GENERATED_NORMALIZED_EXECUTION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ws1:kexpr list`(X_CHOOSE_THEN `tele:kexpr list`(X_CHOOSE_THEN `leafR:kexpr`
   (X_CHOOSE_THEN `es:kexpr list`(X_CHOOSE_THEN `field:kexpr`(X_CHOOSE_THEN `nd:kexpr` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `ws1:kexpr list=ws` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(values:V list)j=SOME(EL j values)` ASSUME_TAC THENL
   [SUBGOAL_THEN `LENGTH(values:V list)=LENGTH(nds:kexpr list)` ASSUME_TAC THENL
     [MP_TAC(SPECL[`source_readFields hi nds`;`S:st_ops`;`cval:kname->(kname->num)->V`;`normalEnv:kenv`;`phi:kname->num`;`rho:num->V`;
       `values:V list`]SOURCE_SPINE_FIT_LENGTH) THEN
      ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH];ALL_TAC] THEN
    SUBGOAL_THEN `j<LENGTH(values:V list)` ASSUME_TAC THENL
     [MP_TAC(REWRITE_RULE[SOURCE_NTH_OPTION_RUN](ASSUME `source_nthOption(nds:kexpr list)j=SOME nd`)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];ASM_REWRITE_TAC[SOURCE_NTH_OPTION]];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`normalEnv:kenv`;`phi:kname->num`;`r:source_calls`;
   `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`hi:num`;`nf:num`;`crest:kexpr`;`ks:source_nest_kind list`;
   `nds:kexpr list`;`body:kexpr`;`roots:source_pos_tree list`;`rho:num->V`;`values:V list`;`j:num`;`nd:kexpr`;
   `EL j(values:V list)`;`fd:num`;`target:num->V`;`reference:num->V`;`k:num`;
   `source_getDefault ws j(EBVar 0)`;`tele:kexpr list`;`leafR:kexpr`;`field:kexpr`;`vs:kexpr list`;`last:kexpr`;
   `args:V list`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`source_getDefault ms t source_defaultMajor`]
   SOURCE_POS_EXECUTED_FIELD_LEAF) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `leaf:kexpr` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`nd:kexpr`;`raw:kexpr`;`leaf:kexpr`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_classified_typed_leaf_theorems=["SOURCE_POS_CLASSIFIED_TYPED_LEAF",SOURCE_POS_CLASSIFIED_TYPED_LEAF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CLASSIFIED TYPED LEAF VERIFIED] %s\n%!" name)source_positivity_classified_typed_leaf_theorems;;
