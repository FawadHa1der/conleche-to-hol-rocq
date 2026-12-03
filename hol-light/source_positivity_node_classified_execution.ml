(* The actual selected constructor, recorded positivity run and class
   comparison produce the emitted recursive field's exact typed occurrence. *)
open Con_leche;;
open Source_positivity_ctor_execution;;
open Source_positivity_readback_context;;

open Source_positivity_node_fitted_telescope;;
open Source_positivity_generated_class_ctor;;
open Source_positivity_classified_typed_execution;;
open Source_class_normal_range;;
open Source_positivity_field_leaf;;
open Source_positivity_stack_variables;;
let SOURCE_POS_NODE_CLASSIFIED_TYPED_EXECUTION = prove
 (`!S D normalEnv cval phi r ctx base node rho X cs cv nf m j fs idx fields
    genEnv tbl forest p tys classes generated major rd c out fieldIndex callee k fd ys result ws args vs last target reference prog hi candidateRho.
   SetTheory S /\ GradedEnvModel S normalEnv cval /\ source_envScoped normalEnv /\ source_callsSound S cval normalEnv phi r /\
   source_lfpFormerRecord S D normalEnv cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval normalEnv /\
   source_ctxFind ctx=Env_find normalEnv /\ LENGTH base=source_hiAt ctx 0 /\
   (!name. MEM name(MAP FST(source_posGroup node)) <=> MEM name(source_lfpNames D)) /\
   source_posNodeFrame r normalEnv ctx node /\ source_posInstNode ctx node /\
   source_lfpKeyContextAt S D normalEnv cval phi(source_keyLevels(source_posKey node))(source_keyArgs(source_posKey node))(source_hiAt ctx(LENGTH(source_posAnc node)))
    (source_posStackVariables ctx(source_posAnc node)base)rho /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node))))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node)))(source_groupKeyFrame S cval normalEnv phi(source_hiAt ctx(LENGTH(source_posAnc node)))(source_keyArgs(source_posKey node))rho))X /\
   source_nestGroupCtors ctx(LENGTH(source_keyArgs(source_posKey node)))(MAP FST(source_posGroup node))=INR cs /\ MEM(cv,nf)cs /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
   source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
   source_lfpCtorReturnGuard D m cv nf /\ source_lfpCtorResult D m j cv nf /\
   source_nameNodup(source_lfpNames D) /\ LENGTH(source_keyLevels(source_posKey node))=LENGTH(source_lfpLparams D) /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_lfpFit S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node)))(source_groupKeyFrame S cval normalEnv phi(source_hiAt ctx(LENGTH(source_posAnc node)))(source_keyArgs(source_posKey node))rho)X m idx j fields /\
   source_posTreeRecords r normalEnv ctx tbl forest /\ MEM node(source_posForest forest) /\
   source_classesNfs r genEnv p tys tbl classes=INR generated /\
   major=source_getDefault generated c source_defaultMajor /\ MEM major generated /\ MEM(cv,nf)(source_majorCtors major) /\
   source_targetClassMatch r genEnv p tys(source_majorOpeners major)(source_majorLevels major)(source_majorArgs major)
    (source_keyLevels(source_posKey node))(MAP(source_replaceFVars(source_nestHoleImg ctx(source_posAnc node)))(source_keyArgs(source_posKey node)))=INR T /\
   ALL(\e. source_fvarRange(source_nfType e)<=source_bs_nP p+source_blockK p)tbl /\
   source_classCtorOf r genEnv p tys rd generated c(cv,nf)=INR out /\
   source_nthOption(source_ctorKinds out)fieldIndex=SOME(SourceFieldRecursive callee k) /\
   source_openPisAtFvars(source_ctorNumFields out)(source_ctorDeclared out)fd=SOME(ys,result) /\
   source_targetPiDomsWith ys(source_ctorWalked out)=SOME ws /\
   source_fvarRange(source_ctorWalked out)<=source_bs_nP p+source_blockK p /\
   LENGTH(source_majorOpeners(source_getDefault generated callee source_defaultMajor))<=source_bs_nP p+source_blockK p /\
   prog=source_posGroupStack ctx(source_posAnc node)(source_keyLevels(source_posKey node))(source_keyArgs(source_posKey node))(source_posGroup node) /\
   hi=source_hiAt ctx(LENGTH(source_posAnc node))+LENGTH(source_posGroup node) /\
   candidateRho=source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node)))
    (source_groupKeyFrame S cval normalEnv phi(source_hiAt ctx(LENGTH(source_posAnc node)))(source_keyArgs(source_posKey node))rho)X(source_posGroup node))rho /\
   source_whnfFrames r normalEnv /\
   (!q h. source_nestHoleImg ctx prog q=SOME h ==> source_bvarBound h=0) /\
   source_nestStackClosed prog /\ source_nestStackRange ctx prog /\
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   source_ctxNumParams ctx<=fd /\ source_memberNames p=source_ctxNames ctx /\
   reference=source_readbackFrame S cval normalEnv phi(source_nestHoleImg ctx prog)hi fd target /\
   source_agreeOff(source_closedHoles hi(source_ctxNumParams ctx)hi)reference candidateRho /\
   source_openPisAtFvars k(source_getDefault ws fieldIndex(EBVar 0))(fd+LENGTH(fields:V list))=SOME(vs,last) /\
   source_spineFit S cval normalEnv phi(source_consValues fields target)
    (source_readFields(fd+LENGTH fields)(MAP source_fvarTypeD vs))args ==>

   ?nds nd raw leaf tele leafR es field.
    source_nthOption nds fieldIndex=SOME nd /\
    source_posOpenedPath r normalEnv ctx prog(hi+fieldIndex)raw nd k leaf /\
    source_posScopedPath ctx prog(hi+fieldIndex)nd((hi+fieldIndex)+k)leaf /\
    source_posFieldLeaf ctx prog leaf(source_posKids node) /\
    source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
    source_framedTypeAt S cval normalEnv phi
     (source_consValues args(source_consValues(source_take fieldIndex fields)candidateRho))((hi+fieldIndex)+k)leaf /\
    st_mem S(spine_apps S(EL fieldIndex fields)args)
     (interp S cval normalEnv(source_readAt((hi+fieldIndex)+k)leaf)phi
      (source_consValues args(source_consValues(source_take fieldIndex fields)candidateRho))) /\
    source_stripPis k(source_getDefault ws fieldIndex(EBVar 0))=SOME(tele,leafR) /\
    source_classLeafAt(source_getDefault generated callee source_defaultMajor)leafR /\
    source_nthOption es fieldIndex=SOME field /\
    source_targetK53 r genEnv p tys(source_getDefault generated callee source_defaultMajor)tele leafR field=INR T /\
    source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars
     (source_fieldOpenImages(source_nestHoleImg ctx prog)hi fd)nd)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(source_classified_typed_execution_spec SOURCE_POS_NODE_FITTED_TELESCOPE
   ["env",`normalEnv:kenv`;"t",`node:source_pos_tree`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `u:klevel`
   (X_CHOOSE_THEN `ks:source_nest_kind list`(X_CHOOSE_THEN `nds:kexpr list`(X_CHOOSE_THEN `body:kexpr`
    (X_CHOOSE_THEN `children:source_pos_tree list` STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(source_classified_typed_execution_spec SOURCE_POS_GENERATED_NODE_CLASS_CTOR
   ["env",`genEnv:kenv`;"roots",`forest:source_pos_tree list`;"u",`node:source_pos_tree`;"ts",`children:source_pos_tree list`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[GSYM(ASSUME `prog=source_posGroupStack ctx(source_posAnc node)(source_keyLevels(source_posKey node))(source_keyArgs(source_posKey node))(source_posGroup node)`);
   GSYM(ASSUME `hi=source_hiAt ctx(LENGTH(source_posAnc node))+LENGTH(source_posGroup node)`);
   ASSUME `major=source_getDefault generated c source_defaultMajor`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_fvarRange(source_nfType(source_nestCtorNf ctx prog hi(source_keyLevels(source_posKey node))(source_keyArgs(source_posKey node))cv nds body))<=source_bs_nP p+source_blockK p` ASSUME_TAC THENL
   [MP_TAC(SPECL[`classes:source_target_major list`;`source_bs_nP p+source_blockK p`;`r:source_calls`;`genEnv:kenv`;
     `p:source_block_shape`;`tys:kexpr list`;`tbl:source_nest_ctor_nf list`;`generated:source_target_major list`]SOURCE_CLASSES_NFS_NORMALS_RANGE) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
    MP_TAC(SPECL[`generated:source_target_major list`;`source_bs_nP p+source_blockK p`]SOURCE_DEFAULT_CLASS_NORMALS_RANGE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(MP_TAC o SPEC `c:num`)] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ASSUME `MEM(source_nestCtorNf ctx prog hi(source_keyLevels(source_posKey node))(source_keyArgs(source_posKey node))cv nds body)
     (FILTER(\e. source_nfCtor e=cv_name cv)(source_majorNfs(source_getDefault generated c source_defaultMajor)))`) THEN
    REWRITE_TAC[MEM_FILTER] THEN SIMP_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `hi=source_hiAt ctx(LENGTH(prog:source_nest_hole list))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_POS_GROUP_STACK_HI];ALL_TAC] THEN
  MP_TAC(source_classified_typed_execution_spec SOURCE_POS_CLASSIFIED_TYPED_EXECUTION
   ["rho",`candidateRho:num->V`;"values",`fields:V list`;"env",`genEnv:kenv`;"roots",`children:source_pos_tree list`;
    "ms",`generated:source_target_major list`;"j",`fieldIndex:num`;"t",`callee:num`;
    "us",`source_keyLevels(source_posKey node)`;"ds",`source_keyArgs(source_posKey node)`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REWRITE_TAC[ASSUME `prog=source_posGroupStack ctx(source_posAnc node)(source_keyLevels(source_posKey node))(source_keyArgs(source_posKey node))(source_posGroup node)`;
     ASSUME `hi=source_hiAt ctx(LENGTH(source_posAnc node))+LENGTH(source_posGroup node)`;
     ASSUME `candidateRho=source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node)))
      (source_groupKeyFrame S cval normalEnv phi(source_hiAt ctx(LENGTH(source_posAnc node)))(source_keyArgs(source_posKey node))rho)X(source_posGroup node))rho`];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nd:kexpr`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `leaf:kexpr`
   (X_CHOOSE_THEN `tele:kexpr list`(X_CHOOSE_THEN `leafR:kexpr`(X_CHOOSE_THEN `es:kexpr list`(X_CHOOSE_THEN `field:kexpr` STRIP_ASSUME_TAC))))))) THEN
  MAP_EVERY EXISTS_TAC[`nds:kexpr list`;`nd:kexpr`;`raw:kexpr`;`leaf:kexpr`;`tele:kexpr list`;`leafR:kexpr`;`es:kexpr list`;`field:kexpr`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC SOURCE_POS_FIELD_LEAF_PARENT THEN EXISTS_TAC `children:source_pos_tree list` THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_node_classified_execution_theorems=[
 "SOURCE_POS_NODE_CLASSIFIED_TYPED_EXECUTION",SOURCE_POS_NODE_CLASSIFIED_TYPED_EXECUTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY NODE CLASSIFIED EXECUTION VERIFIED] %s\n%!" name)source_positivity_node_classified_execution_theorems;;
