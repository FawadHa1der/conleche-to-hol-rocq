(* The named deeper predecessor branch: actual K.53/IH execution,
   concrete generated maps and the finite occurrence descent share the
   same index and payload. No occurrence relation is supplied as a premise. *)
open Con_leche;;
open Source_positivity_container_positive;;
open Source_positivity_instantiated_derivation;;

open Source_positivity_expansion_named_field_descent;;
open Source_positivity_expansion_indexed_context;;
open Source_positivity_owner_domain;;
open Source_positivity_expansion_named_metadata;;
open Source_positivity_leaf_index_guards;;
open Source_positivity_k53_candidate_indices_at;;
open Source_positivity_installed_named_tag;;
open Source_positivity_executed_node_support;;
open Source_positivity_executed_tag_transport;;
open Source_class_pinned_transport;;
open Source_stored_lfp_state;;
open Source_stored_lfp_signature;;
open Source_resolution_reading;;
open Source_declaration_checks;;
open Source_ctor_retained_names;;
open Source_positivity_extended_readback;;
open Source_checked_class_tag_point;;
open Source_positivity_bound_certificate;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_certified_forest;;
open Source_positivity_graph_relation;;
open Source_nest_records;;
let source_installed_named_spec th bindings =
 ISPECL(List.map(fun v->try List.assoc(fst(dest_var v))bindings with Not_found->v)
  (fst(strip_forall(concl th))))th;;
let SOURCE_POS_EXPANSION_INSTALLED_NAMED_PREDECESSOR = prove
 (`!S evalEnv cval phi mode blocks current ctx tbl base roots rows initial dt target b t D sigma X G
   prog parentUs ds grp psi params rho candidate ys hi n us leaf N m value stack d nf f openDepth field tele majDom walked openedVars result p cvs pfvs extra g classRead c major targetClass indices actualDepth callFrame prefix baseRho generatedValues indexReference idx next genEnv rootJ checkedCtors checkedMajors checkedTable delta.
   GradedTransfer S cval evalEnv next genEnv /\ source_retainedNames cval evalEnv next genEnv /\
   GradedEnvModel S genEnv next /\ source_callsSound S next genEnv phi(source_core mode) /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
    ?caps. Env_find genEnv(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   ALL(source_resolved evalEnv)(source_ctxNames ctx) /\ ALL(source_constsResolve evalEnv)(source_ctxParams ctx) /\
   source_resolutionCalls evalEnv evalEnv(source_core mode) /\ source_storedResolved evalEnv evalEnv /\
   source_posInstDeriv(source_core mode)evalEnv ctx rootJ roots /\ source_posInputResolved evalEnv rootJ /\
   source_posJOcc ctx rootJ=[] /\
   source_bs_nP p=LENGTH pfvs /\ source_checkBlockClasses(source_core mode)evalEnv p pfvs checkedCtors=INR(classRead,checkedMajors) /\
   source_classesNfs(source_core mode)genEnv p(MAP cv_type cvs)checkedTable checkedMajors=INR(source_genClasses g) /\
   LENGTH(source_genPrefix g)=LENGTH pfvs+delta /\
   GSat S cval evalEnv(source_variableContext pfvs)phi(source_dropFrame delta(source_consValues prefix baseRho)) /\
   SetTheory S /\ GradedEnvModel S evalEnv cval /\ source_envScoped evalEnv /\
   (!k. source_callsSound S cval evalEnv phi(source_pureKnot mode k)) /\
   source_lfpFormerRecords S evalEnv cval(APPEND blocks[current]) /\
   source_lfpStoredRecords S evalEnv cval blocks /\ source_posExpansionScope evalEnv blocks(source_ctxNames ctx) /\
   source_lfpCtorReturnGuardCoverage evalEnv blocks /\
   source_lfpConstructorCoverage S evalEnv blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage evalEnv cval blocks /\ source_lfpCtorSyntaxCoverage evalEnv blocks /\ source_lfpCtorResultCoverage evalEnv blocks /\
   source_ctxFind ctx=Env_find evalEnv /\ source_lfpNames current=source_ctxNames ctx /\ LENGTH base=source_hiAt ctx 0 /\
   source_posBoundCertifiedForest(source_core mode)evalEnv ctx tbl base roots /\
   ALL(source_posLeafKey ctx)(source_posForest roots) /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   GSat S cval evalEnv(source_variableContext base)phi(source_posReadback S cval evalEnv phi ctx[]dt target) /\
   rows=source_posAnnotateForest roots 1 0 /\ 1<=b /\ b<1+LENGTH(source_posForest roots) /\
   t=source_posIndexedNode rows b /\ D=source_posDatum blocks current rows b /\
   source_posFieldLeaf ctx(source_posGroupStack ctx prog parentUs ds grp)leaf(source_posKids t) /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(source_posGroupStack ctx prog parentUs ds grp)))leaf /\
   source_posAdmissibleValues S cval evalEnv phi ctx base blocks current rows initial dt target b G sigma /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(source_posLevels blocks current rows phi b))(source_lfpWidth D)
    (source_lfpIndexSpace S D(source_posLevels blocks current rows phi b)
     (source_groupKeyFrame S cval evalEnv phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))sigma))X /\
   prog=source_posAnc t /\ parentUs=source_keyLevels(source_posKey t) /\
   ds=source_keyArgs(source_posKey t) /\ grp=source_posGroup t /\
   psi=source_posLevels blocks current rows phi b /\
   params=source_groupKeyFrame S cval evalEnv phi(source_hiAt ctx(LENGTH prog))ds sigma /\
   rho=source_consValues(source_lfpGroupValues S D psi params X grp)sigma /\ candidate=source_consValues ys rho /\
   hi=source_hiAt ctx(LENGTH prog)+LENGTH grp /\
   getAppFn leaf=EConst n us /\
   N=source_storedDatum(APPEND blocks[current])n /\ m=source_lfpMember N n /\
   source_framedTypeAt S cval evalEnv phi candidate(hi+LENGTH ys)leaf /\
   st_mem S value(interp S cval evalEnv(source_readAt(hi+LENGTH ys)leaf)phi candidate) /\
   stack=source_posGroupStack ctx prog parentUs ds grp /\
   source_posScopedPath ctx stack d nf(hi+LENGTH ys)leaf /\
   source_hiAt ctx(LENGTH stack)<=d /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   (!i. i<source_hiAt ctx(LENGTH stack) ==> f i=source_nestHoleImg ctx stack i) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_targetK53(source_core mode)genEnv p(MAP cv_type cvs)major tele majDom field=INR T /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked openDepth=SOME(openedVars,result) /\ source_classLeafAt major majDom /\
   source_ihParts g targetClass(LENGTH tele)walked openDepth=SOME(openedVars,indices) /\
   major=source_getDefault(source_genClasses g)targetClass source_defaultMajor /\
   source_partialImages S cval evalEnv phi(source_fieldOpenImages f d openDepth)(hi+LENGTH ys)actualDepth indexReference callFrame /\
   source_agreeOff(source_closedHoles(hi+LENGTH ys)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH stack)))indexReference candidate /\
   source_callsSound S cval evalEnv phi(source_core mode) /\ source_boundVariables pfvs /\
   GSat S cval evalEnv(source_variableContext pfvs)phi(source_dropFrame extra callFrame) /\
   source_memberNames p=MAP cv_name cvs /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
     ?caps. Env_find evalEnv(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   source_generationReady g /\ major=source_storedClassMajor g classRead c /\ source_majorOpeners major=pfvs /\
   LENGTH(source_majorArgs major)=LENGTH(source_lfpParams N) /\
   ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   source_ctxNumParams ctx<=dt /\ dt=LENGTH(source_genPrefix g) /\ target=source_consValues prefix baseRho /\
   callFrame=source_consValues generatedValues target /\ actualDepth=dt+LENGTH generatedValues /\ actualDepth=LENGTH pfvs+extra /\
   idx=source_classPoint S(source_storedClassData(APPEND blocks[current])g classRead)
    (source_storedClassLevels(APPEND blocks[current])g classRead phi)(source_storedClassMember(APPEND blocks[current])g classRead)c
    (MAP(\a. interp S cval evalEnv(source_readAt actualDepth a)phi callFrame)indices) /\
   st_mem S(c_unionTagged(st_core S)c idx value)(source_fittedClassUnion S(LENGTH(source_readClasses classRead))
    (source_storedClassData(APPEND blocks[current])g classRead)(source_storedClassLevels(APPEND blocks[current])g classRead phi)
    (source_storedClassParams S cval evalEnv phi baseRho prefix g classRead)(source_storedClassMember(APPEND blocks[current])g classRead)) ==>
   ?child frame.
    b<child /\ child<1+LENGTH(source_posForest roots) /\ source_posDepth roots rows b<source_posDepth roots rows child /\
    m<source_lfpWidth(source_posDatum blocks current rows child) /\
    st_mem S idx(source_lfpIndexSpace S(source_posDatum blocks current rows child)(source_posLevels blocks current rows phi child)
     (source_posTrueFrame S cval evalEnv phi ctx rows initial dt target child)m) /\
    source_posCheckedClassTag S cval evalEnv phi ctx blocks current rows initial dt target
     (LENGTH(source_readClasses classRead))(source_storedClassData(APPEND blocks[current])g classRead)
     (source_storedClassLevels(APPEND blocks[current])g classRead phi)(source_storedClassParams S cval evalEnv phi baseRho prefix g classRead)
     (source_storedClassMember(APPEND blocks[current])g classRead)(source_core mode)genEnv p(MAP cv_type cvs)
     (source_storedClassMajor g classRead)child m idx value(c_unionTagged(st_core S)c idx value) /\
    source_posNodeAdmissible S cval evalEnv phi ctx base blocks current rows initial dt target child
     (c_nestAddOwn(st_core S)G b(source_lfpWidth D)
      (source_lfpIndexSpace S D psi(source_posTrueFrame S cval evalEnv phi ctx rows initial dt target b))X)frame /\
    st_mem S value(st_app S(source_lfpCarrier S(source_posDatum blocks current rows child)
      (source_posLevels blocks current rows phi child)frame m)idx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_posPositiveContainerKey ctx)(source_posForest roots)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_core mode`;`evalEnv:kenv`;`ctx:source_nest_ctx`;`rootJ:source_pos_judgement`;
     `roots:source_pos_tree list`]SOURCE_POS_DERIV_POSITIVE_CONTAINER_KEYS) THEN
    ANTS_TAC THENL [MATCH_MP_TAC SOURCE_POS_INST_DERIV_FORGET THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(source_installed_named_spec SOURCE_POS_EXPANSION_NAMED_FIELD_DESCENT ["env",`evalEnv:kenv`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(X_CHOOSE_THEN `u:source_pos_tree`(X_CHOOSE_THEN `np:num`(X_CHOOSE_THEN `child:num`
    (X_CHOOSE_THEN `tau:num->V`(X_CHOOSE_THEN `keyframe:num->V` STRIP_ASSUME_TAC)))))] THEN
  SUBGOAL_THEN `1<=child /\ ~(child=0)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `1<=b`) THEN MP_TAC(ASSUME `b<child`) THEN MESON_TAC[LE_TRANS;LT_IMP_LE;LE_1];ALL_TAC] THEN
  MP_TAC(source_installed_named_spec SOURCE_POS_EXPANSION_INDEXED_CONTEXT
   ["env",`evalEnv:kenv`;"b",`child:num`;"t",`u:source_pos_tree`;"D",`N:source_lfp_datum`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `source_posFieldLeaf ctx stack leaf(source_posKids t) /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH stack))leaf` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `stack=source_posGroupStack ctx prog parentUs ds(grp:(kname#kexpr)list)`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`stack:source_nest_hole list`;`leaf:kexpr`;`source_posKids t`;
   `n:kname`;`us:klevel list`;`np:num`;`cs:(constant_val#num)list`]SOURCE_POS_NAMED_LEAF_INDEX_GUARDS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `MEM u(source_posForest roots)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`roots:source_pos_tree list`;`child:num`]SOURCE_POS_INDEXED_NODE_MEMBER) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[GSYM(ASSUME `rows=source_posAnnotateForest roots 1 0`);
      ASSUME `source_posIndexedNode rows child=u`] THEN DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `source_posPositiveContainerKey ctx u` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  MP_TAC(source_installed_named_spec SOURCE_POS_EXPANSION_NAMED_METADATA ["env",`evalEnv:kenv`;"r",`source_core mode`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(STRIP_ASSUME_TAC))] THEN
  SUBGOAL_THEN `np=LENGTH(source_majorArgs major)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `np=LENGTH(source_lfpParams N)`;ASSUME `LENGTH(source_majorArgs major)=LENGTH(source_lfpParams N)`];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestContainer ctx n=SOME(LENGTH(source_majorArgs major),cs)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `np=LENGTH(source_majorArgs major)`)] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(source_installed_named_spec SOURCE_POS_K53_NAMED_IH_INDICES_AT
   ["env",`genEnv:kenv`;"r",`source_core mode`;"tys",`MAP cv_type(cvs:constant_val list)`;"prog",`stack:source_nest_hole list`;
    "leafDepth",`hi+LENGTH(ys:V list)`;"roots",`source_posKids t`;"dt",`openDepth:num`;"ys",`openedVars:kexpr list`;
    "t",`targetClass:num`;"depth",`actualDepth:num`;"target",`callFrame:num->V`;"rho",`indexReference:num->V`;
    "leafName",`n:kname`;"leafLevels",`us:klevel list`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `ALL(\t. source_posOcc t=[])roots /\ ALL(source_posNodeFrame(source_core mode)evalEnv ctx)(source_posForest roots)` STRIP_ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_POS_BOUND_CERTIFIED_FOREST;SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST]
     (ASSUME `source_posBoundCertifiedForest(source_core mode)evalEnv ctx tbl base roots`)) THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(source_installed_named_spec SOURCE_POS_EXTENDED_READBACK_IMAGES
   ["env",`evalEnv:kenv`;"r",`source_core mode`;"normalEnv",`evalEnv:kenv`;"node",`u:source_pos_tree`;"xs",`generatedValues:V list`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[GSYM(ASSUME `actualDepth=dt+LENGTH(generatedValues:V list)`);
    ASSUME `actualDepth=LENGTH(pfvs:kexpr list)+extra`;GSYM(ASSUME `callFrame=source_consValues generatedValues target`)] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `LENGTH(pfvs:kexpr list)+extra=LENGTH(source_genPrefix g)+LENGTH(generatedValues:V list)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `actualDepth=LENGTH(pfvs:kexpr list)+extra`);GSYM(ASSUME `dt=LENGTH(source_genPrefix g)`)] THEN
    FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `!name:kname. !ci:constant_info. Env_find (evalEnv:kenv) name=SOME ci ==>
   Env_find (genEnv:kenv) name=SOME ci /\ (!psi:kname->num. (next:kname->(kname->num)->V) name psi=cval name psi)` ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC[`name:kname`;`ci:constant_info`] THEN DISCH_TAC THEN
    MP_TAC(SPEC `name:kname`(REWRITE_RULE[SOURCE_RETAINED_NAMES]
     (ASSUME `source_retainedNames(cval:kname->(kname->num)->V)evalEnv next genEnv`))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SOURCE_RESOLVED;ASSUME `Env_find (evalEnv:kenv) name=SOME(ci:constant_info)`;distinctness "option"];
      DISCH_THEN(fun th->ACCEPT_TAC(REWRITE_RULE[ASSUME `Env_find (evalEnv:kenv) name=SOME(ci:constant_info)`]th))];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFormerRecord S N genEnv next` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_FORMER_RECORD_EXTEND THEN
    MAP_EVERY EXISTS_TAC[`evalEnv:kenv`;`cval:kname->(kname->num)->V`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFormerEntry N genEnv m n cv caps` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_FORMER_ENTRY_EXTEND THEN EXISTS_TAC `evalEnv:kenv` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
     MAP_EVERY X_GEN_TAC[`name:kname`;`ci:constant_info`] THEN DISCH_TAC THEN
     MP_TAC(SPECL[`name:kname`;`ci:constant_info`](ASSUME
      `!name:kname. !ci:constant_info. Env_find (evalEnv:kenv) name=SOME ci ==>
       Env_find (genEnv:kenv) name=SOME ci /\ (!psi:kname->num. (next:kname->(kname->num)->V) name psi=cval name psi)`)) THEN
     ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]];ALL_TAC] THEN
  SUBGOAL_THEN `source_retainedNames(source_lfpFrozenValues N)(source_lfpFrozenEnv N)next genEnv` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RETAINED_NAMES_TRANS THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`evalEnv:kenv`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`source_core mode`;`evalEnv:kenv`;`ctx:source_nest_ctx`;`rootJ:source_pos_judgement`;
   `roots:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`;`child:num`;`u:source_pos_tree`]
   SOURCE_POS_EXECUTED_NODE_SUPPORT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`evalEnv:kenv`;`next:kname->(kname->num)->V`;
   `genEnv:kenv`;`phi:kname->num`;`baseRho:num->V`;`prefix:V list`;`pfvs:kexpr list`;`source_core mode`;
   `p:source_block_shape`;`checkedCtors:((constant_val#num)list)list`;`classRead:source_class_read`;
   `checkedMajors:source_target_major list`;`genEnv:kenv`;`MAP cv_type(cvs:constant_val list)`;
   `checkedTable:source_nest_ctor_nf list`;`g:source_class_gen`;`delta:num`]SOURCE_CHECKED_CLASS_PARAMETERS_TRANSFER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `source_storedClassParams S next genEnv phi baseRho prefix g classRead=
   source_storedClassParams S cval evalEnv phi baseRho prefix g classRead` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[FUN_EQ_THM] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S(c_unionTagged(st_core S)c idx value)(source_fittedClassUnion S(LENGTH(source_readClasses classRead))
   (source_storedClassData(APPEND blocks[current])g classRead)(source_storedClassLevels(APPEND blocks[current])g classRead phi)
   (source_storedClassParams S next genEnv phi baseRho prefix g classRead)(source_storedClassMember(APPEND blocks[current])g classRead))`
   ASSUME_TAC THENL [REWRITE_TAC[ASSUME `source_storedClassParams S next genEnv phi baseRho prefix g classRead=
   source_storedClassParams S cval evalEnv phi baseRho prefix g classRead`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_posCheckedClassTag S next genEnv phi ctx blocks current rows initial dt target
   (LENGTH(source_readClasses classRead))(source_storedClassData(APPEND blocks[current])g classRead)
   (source_storedClassLevels(APPEND blocks[current])g classRead phi)(source_storedClassParams S next genEnv phi baseRho prefix g classRead)
   (source_storedClassMember(APPEND blocks[current])g classRead)(source_core mode)genEnv p(MAP cv_type cvs)
   (source_storedClassMajor g classRead)child m idx value(c_unionTagged(st_core S)c idx value)` ASSUME_TAC THENL
   [MP_TAC(source_installed_named_spec SOURCE_POS_K53_INSTALLED_NAMED_TAG
     ["env",`evalEnv:kenv`;"out",`genEnv:kenv`;"r",`source_core mode`;"target",`callFrame:num->V`;"target0",`target:num->V`;"b",`child:num`;
      "node",`u:source_pos_tree`;"D",`N:source_lfp_datum`;"prog",`source_posAnc u`;
      "ls",`source_keyLevels(source_posKey u)`;"ds",`source_keyArgs(source_posKey u)`;
      "hi",`source_hiAt ctx(LENGTH(source_posAnc u))`;
      "reference",`source_posReadback S cval evalEnv phi ctx(source_posAnc u)dt target`;
      "vars",`source_posStackVariables ctx(source_posAnc u)base`;"rd",`classRead:source_class_read`;"rho",`baseRho:num->V`;
      "fields",`generatedValues:V list`;"y",`value:V`;"leafDepth",`hi+LENGTH(ys:V list)`;
      "roots",`source_posKids t`;"ys",`openedVars:kexpr list`;"normalEnv",`evalEnv:kenv`;"name",`n:kname`;"leafLevels",`us:klevel list`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY REFL_TAC THEN
      ASM_REWRITE_TAC[ASSUME `source_posKey u=SourceNestKey n us(source_take np(getAppArgs leaf))`;SOURCE_KEYNAME];
      DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(source_installed_named_spec SOURCE_POS_EXECUTED_TAG_TRANSFER
   ["env",`evalEnv:kenv`;"out",`genEnv:kenv`;"b",`child:num`;"rho",`baseRho:num->V`;"rd",`classRead:source_class_read`;
    "data",`source_storedClassData(APPEND blocks[current])g classRead`;
    "levels",`source_storedClassLevels(APPEND blocks[current])g classRead phi`;
    "member",`source_storedClassMember(APPEND blocks[current])g classRead`;"compareEnv",`genEnv:kenv`;
    "tys",`MAP cv_type(cvs:constant_val list)`;"majors",`source_storedClassMajor g classRead`;
    "y",`value:V`;"u",`c_unionTagged(st_core S)c idx value`;"vars",`pfvs:kexpr list`;
    "ctors",`checkedCtors:((constant_val#num)list)list`;"ms",`checkedMajors:source_target_major list`;
    "tbl",`checkedTable:source_nest_ctor_nf list`;"extra",`delta:num`;"j",`rootJ:source_pos_judgement`;
    "r",`source_core mode`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(fun th->MP_TAC(fst(EQ_IMP_RULE th))) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC]] THEN
  SUBGOAL_THEN `idx=source_tupW S(source_lfpIndexLevel N(Level_substFn phi(source_lfpLparams N)us)m)
   (MAP(\a. interp S cval evalEnv(source_readAt(hi+LENGTH(ys:V list))a)phi candidate)(source_drop np(getAppArgs leaf)))` ASSUME_TAC THENL
   [MP_TAC(source_installed_named_spec SOURCE_POS_CHECKED_CLASS_TAG_POINT
     ["env",`evalEnv:kenv`;"count",`LENGTH(source_readClasses classRead)`;"data",`source_storedClassData(APPEND blocks[current])g classRead`;
      "levels",`source_storedClassLevels(APPEND blocks[current])g classRead phi`;
      "params",`source_storedClassParams S cval evalEnv phi baseRho prefix g classRead`;
      "member",`source_storedClassMember(APPEND blocks[current])g classRead`;"r",`source_core mode`;"compareEnv",`genEnv:kenv`;
      "tys",`MAP cv_type(cvs:constant_val list)`;"majors",`source_storedClassMajor g classRead`;"b",`child:num`;"y",`value:V`;
      "values",`MAP(\a. interp S cval evalEnv(source_readAt actualDepth a)phi callFrame)(indices:kexpr list)`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[GSYM(ASSUME `idx=source_classPoint S(source_storedClassData(APPEND blocks[current])g classRead)
      (source_storedClassLevels(APPEND blocks[current])g classRead phi)(source_storedClassMember(APPEND blocks[current])g classRead)c
      (MAP(\a. interp S cval evalEnv(source_readAt actualDepth a)phi callFrame)indices)`);
      ASSUME `source_posDatum blocks current rows child=N`;
      ASSUME `source_posLevels blocks current rows phi child=Level_substFn phi(source_lfpLparams N)us`;
      ASSUME `MAP(\a. interp S cval evalEnv(source_readAt actualDepth a)phi callFrame)indices=
       MAP(\a. interp S cval evalEnv(source_readAt(hi+LENGTH(ys:V list))a)phi candidate)(source_drop(LENGTH(source_majorArgs major))(getAppArgs leaf))`;
      GSYM(ASSUME `np=LENGTH(source_majorArgs major)`)] THEN DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`child:num`;`keyframe:num->V`] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[ASSUME `source_posDatum blocks current rows child=N`;
   ASSUME `source_posLevels blocks current rows phi child=Level_substFn phi(source_lfpLparams N)us`;
   ASSUME `idx=source_tupW S(source_lfpIndexLevel N(Level_substFn phi(source_lfpLparams N)us)m)
    (MAP(\a. interp S cval evalEnv(source_readAt(hi+LENGTH(ys:V list))a)phi candidate)(source_drop np(getAppArgs leaf)))`] THEN FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_expansion_installed_named_predecessor_theorems=["SOURCE_POS_EXPANSION_INSTALLED_NAMED_PREDECESSOR",SOURCE_POS_EXPANSION_INSTALLED_NAMED_PREDECESSOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY EXPANSION INSTALLED NAMED PREDECESSOR VERIFIED] %s\n%!" name)source_positivity_expansion_installed_named_predecessor_theorems;;
