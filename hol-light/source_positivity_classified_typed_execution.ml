(* The exact classified occurrence retains its typed leaf and the executed
   comparison/erasure witnesses together at the emitted opening. *)
open Con_leche;;
open Source_positivity_classified_typed_leaf;;
open Source_positivity_generated_normalized_execution;;
let source_classified_typed_execution_spec th bindings =
 ISPECL(List.map(fun v->try List.assoc(fst(dest_var v))bindings with Not_found->v)
  (fst(strip_forall(concl th))))th;;
let SOURCE_POS_CLASSIFIED_TYPED_EXECUTION = prove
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
   ?nd raw leaf tele leafR es field.
    source_nthOption nds j=SOME nd /\
    source_posOpenedPath r normalEnv ctx prog(hi+j)raw nd k leaf /\
    source_posScopedPath ctx prog(hi+j)nd((hi+j)+k)leaf /\
    source_posFieldLeaf ctx prog leaf roots /\
    source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
    source_framedTypeAt S cval normalEnv phi
     (source_consValues args(source_consValues(source_take j values)rho))((hi+j)+k)leaf /\
    st_mem S(spine_apps S(EL j values)args)
     (interp S cval normalEnv(source_readAt((hi+j)+k)leaf)phi
      (source_consValues args(source_consValues(source_take j values)rho))) /\
    source_stripPis k(source_getDefault ws j(EBVar 0))=SOME(tele,leafR) /\
    source_classLeafAt(source_getDefault ms t source_defaultMajor)leafR /\
    source_targetPiDomsWith ys(source_nfType(source_nestCtorNf ctx prog hi us ds cv nds body))=SOME es /\
    source_nthOption es j=SOME field /\
    source_targetK53 r env p tys(source_getDefault ms t source_defaultMajor)tele leafR field=INR T /\
    source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars
     (source_fieldOpenImages(source_nestHoleImg ctx prog)hi fd)nd)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_POS_CLASSIFIED_TYPED_LEAF) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nd:kexpr`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `leaf:kexpr` STRIP_ASSUME_TAC))) THEN
  MP_TAC(source_classified_typed_execution_spec SOURCE_POS_GENERATED_NORMALIZED_EXECUTION["b",`fd:num`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ws1:kexpr list`(X_CHOOSE_THEN `tele:kexpr list`(X_CHOOSE_THEN `leafR:kexpr`
   (X_CHOOSE_THEN `es:kexpr list`(X_CHOOSE_THEN `field:kexpr`(X_CHOOSE_THEN `nd1:kexpr` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `ws1:kexpr list=ws` SUBST_ALL_TAC THENL
   [MESON_TAC[ASSUME `source_targetPiDomsWith ys(source_ctorWalked out)=SOME(ws1:kexpr list)`;
     ASSUME `source_targetPiDomsWith ys(source_ctorWalked out)=SOME(ws:kexpr list)`;injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `nd1:kexpr=nd` SUBST_ALL_TAC THENL
   [MESON_TAC[ASSUME `source_nthOption(nds:kexpr list)j=SOME(nd1:kexpr)`;
     ASSUME `source_nthOption(nds:kexpr list)j=SOME(nd:kexpr)`;injectivity "option"];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`nd:kexpr`;`raw:kexpr`;`leaf:kexpr`;`tele:kexpr list`;`leafR:kexpr`;`es:kexpr list`;`field:kexpr`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_classified_typed_execution_theorems=[
 "SOURCE_POS_CLASSIFIED_TYPED_EXECUTION",SOURCE_POS_CLASSIFIED_TYPED_EXECUTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CLASSIFIED TYPED EXECUTION VERIFIED] %s\n%!" name)source_positivity_classified_typed_execution_theorems;;
