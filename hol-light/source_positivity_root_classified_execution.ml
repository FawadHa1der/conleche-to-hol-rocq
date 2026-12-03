(* Actual root stored fields and class comparison jointly determine
   the emitted recursive call's typed genuine positivity leaf. *)
open Con_leche;;
open Source_nested_image_closure;;
open Source_restored_range;;

open Source_positivity_root_fitted_telescope;;
open Source_positivity_root_matched_class_ctor;;
open Source_positivity_classified_typed_execution;;
open Source_positivity_ctor_execution;;
open Source_class_normal_range;;
let SOURCE_POS_ROOT_CLASSIFIED_TYPED_EXECUTION = prove
 (`!S D cval normalEnv phi r ctx holes p outs iws params X rho m j fs cv nf cs roots fields idx
    genEnv css tbl tys classes generated major rd c out fieldIndex callee k fd ys result ws args vs last target reference.
   SetTheory S /\ source_callsSound S cval normalEnv phi r /\
   D=source_recordedLfpData S cval normalEnv ctx iws p outs /\
   source_ctxNames ctx=source_memberNames p /\ m<LENGTH(source_ctxNames ctx) /\
   (!psi. ALL2(ALL2(source_ctorDomainReading S cval normalEnv psi(source_hiAt ctx 0)
      (MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes))
      (MAP source_ms_ctors(source_bs_members p))outs) /\
   source_nthOption(source_ms_ctors(source_blockMemberAt p m))j=SOME(cv,nf) /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_posDeriv r normalEnv ctx(SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))
    (source_ctxParams ctx)(source_ctxNames ctx)holes cs)roots /\ MEM(cv,nf)cs /\
   source_lfpCtorRawSyntax cv /\
   LENGTH(source_ctxNames ctx)=LENGTH(holes:kexpr list) /\
   source_hiAt ctx 0=LENGTH(APPEND(source_ctxParams ctx)holes) /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   rho=source_lfpFrame S D phi params X /\
   GSat S cval normalEnv(source_variableContext(APPEND(source_ctxParams ctx)holes))phi rho /\
   source_lfpFit S D phi params X m idx j fields /\
   source_posRootRecords r normalEnv ctx holes css tbl /\ MEM cs css /\
   source_classesNfs r genEnv p tys tbl classes=INR generated /\
   major=source_getDefault generated c source_defaultMajor /\ MEM major generated /\ MEM(cv,nf)(source_majorCtors major) /\
   source_targetClassMatch r genEnv p tys(source_majorOpeners major)(source_majorLevels major)(source_majorArgs major)
    (MAP LParam(source_ctxLps ctx))(MAP(source_replaceFVars(source_nestHoleImg ctx([])))(source_ctxParams ctx))=INR T /\
   ALL(\e. source_fvarRange(source_nfType e)<=source_bs_nP p+source_blockK p)tbl /\
   source_classCtorOf r genEnv p tys rd generated c(cv,nf)=INR out /\
   source_nthOption(source_ctorKinds out)fieldIndex=SOME(SourceFieldRecursive callee k) /\
   source_openPisAtFvars(source_ctorNumFields out)(source_ctorDeclared out)fd=SOME(ys,result) /\
   source_targetPiDomsWith ys(source_ctorWalked out)=SOME ws /\
   source_fvarRange(source_ctorWalked out)<=source_bs_nP p+source_blockK p /\
   LENGTH(source_majorOpeners(source_getDefault generated callee source_defaultMajor))<=source_bs_nP p+source_blockK p /\
   source_whnfFrames r normalEnv /\
   (!q h. source_nestHoleImg ctx [] q=SOME h ==> source_bvarBound h=0) /\
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   source_ctxNumParams ctx<=fd /\ source_memberNames p=source_ctxNames ctx /\
   reference=source_readbackFrame S cval normalEnv phi(source_nestHoleImg ctx [])(source_hiAt ctx 0) fd target /\
   source_agreeOff(source_closedHoles (source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0))reference rho /\
   source_openPisAtFvars k(source_getDefault ws fieldIndex(EBVar 0))(fd+LENGTH(fields:V list))=SOME(vs,last) /\
   source_spineFit S cval normalEnv phi(source_consValues fields target)
    (source_readFields(fd+LENGTH fields)(MAP source_fvarTypeD vs))args ==>
   ?nds nd raw leaf tele leafR es field.
    source_nthOption nds fieldIndex=SOME nd /\
    source_posOpenedPath r normalEnv ctx []((source_hiAt ctx 0)+fieldIndex)raw nd k leaf /\
    source_posScopedPath ctx []((source_hiAt ctx 0)+fieldIndex)nd(((source_hiAt ctx 0)+fieldIndex)+k)leaf /\
    source_posFieldLeaf ctx [] leaf(roots) /\
    source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx 0)leaf /\
    source_framedTypeAt S cval normalEnv phi
     (source_consValues args(source_consValues(source_take fieldIndex fields)rho))(((source_hiAt ctx 0)+fieldIndex)+k)leaf /\
    st_mem S(spine_apps S(EL fieldIndex fields)args)
     (interp S cval normalEnv(source_readAt(((source_hiAt ctx 0)+fieldIndex)+k)leaf)phi
      (source_consValues args(source_consValues(source_take fieldIndex fields)rho))) /\
    source_stripPis k(source_getDefault ws fieldIndex(EBVar 0))=SOME(tele,leafR) /\
    source_classLeafAt(source_getDefault generated callee source_defaultMajor)leafR /\
    source_nthOption es fieldIndex=SOME field /\
    source_targetK53 r genEnv p tys(source_getDefault generated callee source_defaultMajor)tele leafR field=INR T /\
    source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars
     (source_fieldOpenImages(source_nestHoleImg ctx [])(source_hiAt ctx 0) fd)nd)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(source_classified_typed_execution_spec SOURCE_POS_ROOT_FITTED_TELESCOPE["env",`normalEnv:kenv`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `u:klevel`
   (X_CHOOSE_THEN `ks:source_nest_kind list`(X_CHOOSE_THEN `nds:kexpr list`(X_CHOOSE_THEN `body:kexpr`
    (X_CHOOSE_THEN `children:source_pos_tree list` STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(source_classified_typed_execution_spec SOURCE_POS_MATCHED_ROOT_CLASS_CTOR["env",`genEnv:kenv`;"ts",`children:source_pos_tree list`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[ASSUME `major=source_getDefault generated c source_defaultMajor`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_fvarRange(source_nfType(source_nestCtorNf ctx [] (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)cv nds body))<=source_bs_nP p+source_blockK p` ASSUME_TAC THENL
   [MP_TAC(SPECL[`classes:source_target_major list`;`source_bs_nP p+source_blockK p`;`r:source_calls`;`genEnv:kenv`;
     `p:source_block_shape`;`tys:kexpr list`;`tbl:source_nest_ctor_nf list`;`generated:source_target_major list`]SOURCE_CLASSES_NFS_NORMALS_RANGE) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
    MP_TAC(SPECL[`generated:source_target_major list`;`source_bs_nP p+source_blockK p`]SOURCE_DEFAULT_CLASS_NORMALS_RANGE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(MP_TAC o SPEC `c:num`)] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ASSUME `MEM(source_nestCtorNf ctx [] (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)cv nds body)
     (FILTER(\e. source_nfCtor e=cv_name cv)(source_majorNfs(source_getDefault generated c source_defaultMajor)))`) THEN
    REWRITE_TAC[MEM_FILTER] THEN SIMP_TAC[];ALL_TAC] THEN
  MP_TAC(source_classified_typed_execution_spec SOURCE_POS_CLASSIFIED_TYPED_EXECUTION
   ["prog",`[]:source_nest_hole list`;"hi",`source_hiAt ctx 0`;"values",`fields:V list`;"env",`genEnv:kenv`;"roots",`children:source_pos_tree list`;
    "ms",`generated:source_target_major list`;"j",`fieldIndex:num`;"t",`callee:num`;
    "us",`MAP LParam(source_ctxLps ctx)`;"ds",`source_ctxParams ctx`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[LENGTH;SOURCE_NEST_STACK_CLOSED;SOURCE_NEST_STACK_RANGE;ALL];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nd:kexpr`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `leaf:kexpr`
   (X_CHOOSE_THEN `tele:kexpr list`(X_CHOOSE_THEN `leafR:kexpr`(X_CHOOSE_THEN `es:kexpr list`(X_CHOOSE_THEN `field:kexpr` STRIP_ASSUME_TAC))))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LENGTH]) THEN
  MAP_EVERY EXISTS_TAC[`nds:kexpr list`;`nd:kexpr`;`raw:kexpr`;`leaf:kexpr`;`tele:kexpr list`;`leafR:kexpr`;`es:kexpr list`;`field:kexpr`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC SOURCE_POS_FIELD_LEAF_PARENT THEN EXISTS_TAC `children:source_pos_tree list` THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_root_classified_execution_theorems=[
 "SOURCE_POS_ROOT_CLASSIFIED_TYPED_EXECUTION",SOURCE_POS_ROOT_CLASSIFIED_TYPED_EXECUTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY ROOT CLASSIFIED EXECUTION VERIFIED] %s\n%!" name)source_positivity_root_classified_execution_theorems;;
