(* Actual installed comparison and historically typed fields classify
   current and inherited nonroot predecessors. The executed source stages
   derive the checked tag and frozen owner-index fit internally. *)
open Con_leche;;
open Source_positivity_nonroot_typed_owner_fit_at;;
open Source_positivity_nonroot_executed_descent_at;;
open Source_positivity_installed_hole_tag;;
open Source_positivity_executed_tag_transport;;
open Source_positivity_executed_node_support;;
open Source_class_pinned_transport;;
open Source_positivity_group_owner_image;;
open Source_positivity_admissible_values;;
open Source_positivity_graph_relation;;
open Source_nest_records;;
open Source_stored_lfp_state;;
open Source_stored_lfp_signature;;
open Source_resolution_reading;;
open Source_declaration_checks;;
open Source_ctor_retained_names;;
let SOURCE_POS_INSTALLED_NONROOT_PREDECESSOR = prove
 (`!S cval genEnv evalEnv phi r callFrame p pfvs cvs extra ctx blocks current rows initial dt target owner node D m n cv caps
   ownerProg ls ds hi reference vars g rd baseRho prefix generatedValues c idx value major stack d nf leafDepth leaf leafRoots f openDepth field tele majDom walked openedVars result slot ty forest normalEnv caller callerNode callerProg callerUs callerDs grp h base sigma callerParams X G xs candidate indices targetClass actualDepth indexReference values next rootJ checkedCtors checkedMajors checkedTable delta.
   GradedTransfer S cval evalEnv next genEnv /\ source_retainedNames cval evalEnv next genEnv /\
   GradedEnvModel S genEnv next /\ source_callsSound S next genEnv phi r /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
    ?caps. Env_find genEnv(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   ALL(source_resolved evalEnv)(source_ctxNames ctx) /\ ALL(source_constsResolve evalEnv)(source_ctxParams ctx) /\
   source_resolutionCalls evalEnv evalEnv r /\ source_storedResolved evalEnv evalEnv /\
   source_posInstDeriv r evalEnv ctx rootJ forest /\ source_posInputResolved evalEnv rootJ /\ source_posJOcc ctx rootJ=[] /\
   source_bs_nP p=LENGTH pfvs /\ source_checkBlockClasses r evalEnv p pfvs checkedCtors=INR(rd,checkedMajors) /\
   source_classesNfs r genEnv p(MAP cv_type cvs)checkedTable checkedMajors=INR(source_genClasses g) /\
   LENGTH(source_genPrefix g)=LENGTH pfvs+delta /\
   GSat S cval evalEnv(source_variableContext pfvs)phi(source_dropFrame delta(source_consValues prefix baseRho)) /\
   SetTheory S /\ GradedEnvModel S evalEnv cval /\ source_callsSound S cval evalEnv phi r /\ source_boundVariables pfvs /\
   GSat S cval evalEnv(source_variableContext pfvs)phi(source_dropFrame extra callFrame) /\ source_memberNames p=MAP cv_name cvs /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
     ?caps. Env_find evalEnv(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   ~(owner=0) /\ node=source_posIndexedNode rows owner /\ D=source_posDatum blocks current rows owner /\
   ownerProg=source_posAnc node /\ ls=source_keyLevels(source_posKey node) /\ ds=source_keyArgs(source_posKey node) /\
   source_lfpFormerRecords S evalEnv cval(APPEND blocks[current]) /\ MEM D(APPEND blocks[current]) /\
   MEM(source_keyName(source_posKey node))(source_lfpNames D) /\ MEM n(source_lfpNames D) /\
   m=source_lfpMember D n /\ hi=source_hiAt ctx(LENGTH ownerProg) /\
   reference=source_posReadback S cval evalEnv phi ctx ownerProg dt target /\
   source_lfpFormerRecord S D evalEnv cval /\ source_lfpFormerEntry D evalEnv m n cv caps /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval evalEnv /\
   source_lfpKeyContextAt S D evalEnv cval phi ls ds hi vars reference /\
   source_partialImages S cval evalEnv phi(source_nestHoleImg ctx ownerProg)hi(LENGTH(pfvs:kexpr list)+extra)reference callFrame /\
   source_generationReady g /\ major=source_storedClassMajor g rd c /\
   source_majorOpeners major=pfvs /\
   LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D) /\
   callFrame=source_consValues generatedValues(source_consValues prefix baseRho) /\
   LENGTH(pfvs:kexpr list)+extra=LENGTH(source_genPrefix g)+LENGTH(generatedValues:V list) /\
   st_mem S(c_unionTagged(st_core S)c idx value)(source_fittedClassUnion S(LENGTH(source_readClasses rd))
    (source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)
    (source_storedClassParams S cval evalEnv phi baseRho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)) /\
   source_posScopedPath ctx stack d nf leafDepth leaf /\ source_posFieldLeaf ctx stack leaf leafRoots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH stack))leaf /\
   source_hiAt ctx(LENGTH stack)<=d /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   (!i. i<source_hiAt ctx(LENGTH stack) ==> f i=source_nestHoleImg ctx stack i) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_targetK53 r genEnv p(MAP cv_type cvs)major tele majDom field=INR T /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked openDepth=SOME(openedVars,result) /\ source_classLeafAt major majDom /\
   getAppFn leaf=EFVar slot ty /\
   LENGTH ds=LENGTH(source_majorArgs major) /\
   rows=source_posAnnotateForest forest 1 0 /\ ALL(\t. source_posOcc t=[])forest /\
   ALL(source_posNodeFrame r normalEnv ctx)(source_posForest forest) /\
   1<=caller /\ caller<1+LENGTH(source_posForest forest) /\
   callerNode=source_posIndexedNode rows caller /\ callerProg=source_posAnc callerNode /\
   callerUs=source_keyLevels(source_posKey callerNode) /\ callerDs=source_keyArgs(source_posKey callerNode) /\
   grp=source_posGroup callerNode /\ stack=source_posGroupStack ctx callerProg callerUs callerDs grp /\
   source_nestHoleAt ctx stack slot=SOME h /\
   owner=(if slot<source_hiAt ctx(LENGTH callerProg) then source_posOwnerAt ctx rows caller slot else caller) /\
   n=source_keyName(source_holeKey h) /\
   source_posAdmissibleValues S cval evalEnv phi ctx base blocks current rows initial dt target caller G sigma /\
   source_lfpFormerRecord S(source_posDatum blocks current rows caller)evalEnv cval /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames(source_posDatum blocks current rows caller))) /\
   c_inTupleSpace(st_core S)
    (source_lfpLevel(source_posDatum blocks current rows caller)(source_posLevels blocks current rows phi caller))
    (source_lfpWidth(source_posDatum blocks current rows caller))
    (source_lfpIndexSpace S(source_posDatum blocks current rows caller)(source_posLevels blocks current rows phi caller)callerParams)X /\
   (!k. k<source_lfpWidth(source_posDatum blocks current rows caller) ==>
    source_teleEq S(source_lfpFrozenValues(source_posDatum blocks current rows caller))
     (source_lfpFrozenEnv(source_posDatum blocks current rows caller))(source_posLevels blocks current rows phi caller)
     callerParams(source_posTrueFrame S cval evalEnv phi ctx rows initial dt target caller)
     (source_lfpIndices(source_posDatum blocks current rows caller)k)) /\
   leafDepth=source_hiAt ctx(LENGTH callerProg)+LENGTH grp+LENGTH xs /\
   candidate=source_consValues xs(source_consValues(source_lfpGroupValues S(source_posDatum blocks current rows caller)
     (source_posLevels blocks current rows phi caller)callerParams X grp)sigma) /\
   st_mem S value(interp S cval evalEnv(source_readAt leafDepth leaf)phi candidate) /\
   source_ihParts g targetClass(LENGTH tele)walked openDepth=SOME(openedVars,indices) /\
   major=source_getDefault(source_genClasses g)targetClass source_defaultMajor /\
   source_partialImages S cval evalEnv phi(source_fieldOpenImages f d openDepth)leafDepth actualDepth indexReference callFrame /\
   source_agreeOff(source_closedHoles leafDepth(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH stack)))indexReference candidate /\
   values=MAP(\a. interp S cval evalEnv(source_readAt actualDepth a)phi callFrame)indices /\
   idx=source_classPoint S(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassMember(APPEND blocks[current])g rd)c values /\
   source_envScoped evalEnv /\ source_ctxFind ctx=Env_find evalEnv /\ LENGTH base=source_hiAt ctx 0 /\
   source_boundVariables(source_posStackVariables ctx callerProg base) /\ source_posInstNode ctx node /\
   source_framedTypeAt S cval evalEnv phi candidate leafDepth leaf  ==>
   owner<1+LENGTH(source_posForest forest) /\ m<source_lfpWidth(source_posDatum blocks current rows owner) /\
   st_mem S idx(source_lfpIndexSpace S(source_posDatum blocks current rows owner)(source_posLevels blocks current rows phi owner)
    (source_posTrueFrame S cval evalEnv phi ctx rows initial dt target owner)m) /\
   source_posCheckedClassTag S cval evalEnv phi ctx blocks current rows initial dt target
    (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval evalEnv phi baseRho prefix g rd)
    (source_storedClassMember(APPEND blocks[current])g rd)r genEnv p(MAP cv_type cvs)(source_storedClassMajor g rd)
    owner m idx value(c_unionTagged(st_core S)c idx value) /\
   ((owner=caller /\ st_mem S value(st_app S(X m)idx)) \/ G owner m idx value)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!name:kname. !ci:constant_info. Env_find (evalEnv:kenv) name=SOME ci ==>
   Env_find (genEnv:kenv) name=SOME ci /\ (!psi:kname->num. (next:kname->(kname->num)->V) name psi=cval name psi)` ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC[`name:kname`;`ci:constant_info`] THEN DISCH_TAC THEN
    MP_TAC(SPEC `name:kname`(REWRITE_RULE[SOURCE_RETAINED_NAMES]
     (ASSUME `source_retainedNames(cval:kname->(kname->num)->V)evalEnv next genEnv`))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SOURCE_RESOLVED;ASSUME `Env_find (evalEnv:kenv) name=SOME(ci:constant_info)`;distinctness "option"];
      DISCH_THEN(fun th->ACCEPT_TAC(REWRITE_RULE[ASSUME `Env_find (evalEnv:kenv) name=SOME(ci:constant_info)`]th))];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFormerRecords S genEnv next(APPEND blocks[current])` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_FORMER_RECORDS_EXTEND THEN
    MAP_EVERY EXISTS_TAC[`evalEnv:kenv`;`cval:kname->(kname->num)->V`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFormerRecord S D genEnv next` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_FORMER_RECORD_EXTEND THEN
    MAP_EVERY EXISTS_TAC[`evalEnv:kenv`;`cval:kname->(kname->num)->V`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFormerEntry D genEnv m n cv caps` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_FORMER_ENTRY_EXTEND THEN EXISTS_TAC `evalEnv:kenv` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
     MAP_EVERY X_GEN_TAC[`name:kname`;`ci:constant_info`] THEN DISCH_TAC THEN
     MP_TAC(SPECL[`name:kname`;`ci:constant_info`](ASSUME
      `!name:kname. !ci:constant_info. Env_find (evalEnv:kenv) name=SOME ci ==>
       Env_find (genEnv:kenv) name=SOME ci /\ (!psi:kname->num. (next:kname->(kname->num)->V) name psi=cval name psi)`)) THEN
     ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]];ALL_TAC] THEN
  SUBGOAL_THEN `source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)next genEnv` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RETAINED_NAMES_TRANS THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`evalEnv:kenv`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(source_nonroot_fit_at_spec SOURCE_POS_GROUP_HOLE_OWNER_IMAGE
   ["ts",`forest:source_pos_tree list`;"env",`normalEnv:kenv`;"b",`caller:num`;"t",`callerNode:source_pos_tree`;
    "prog",`callerProg:source_nest_hole list`;"us",`callerUs:klevel list`;"ds",`callerDs:kexpr list`;"dt",`openDepth:num`]) THEN
  REWRITE_TAC[GSYM(ASSUME `stack=source_posGroupStack ctx callerProg callerUs callerDs(grp:(kname#kexpr)list)`)] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[GSYM(ASSUME `(node:source_pos_tree)=source_posIndexedNode rows owner`);GSYM(ASSUME `ownerProg=source_posAnc node`);
    GSYM(ASSUME `ls=source_keyLevels(source_posKey node)`);GSYM(ASSUME `ds=source_keyArgs(source_posKey node)`);
    GSYM(ASSUME `n=source_keyName(source_holeKey h)`)] THEN STRIP_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`evalEnv:kenv`;`ctx:source_nest_ctx`;`rootJ:source_pos_judgement`;
   `forest:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`;`owner:num`;`node:source_pos_tree`]
   SOURCE_POS_EXECUTED_NODE_SUPPORT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LE_1];
   REWRITE_TAC[GSYM(ASSUME `ownerProg=source_posAnc node`);GSYM(ASSUME `ds=source_keyArgs(source_posKey node)`)] THEN STRIP_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`evalEnv:kenv`;`next:kname->(kname->num)->V`;
   `genEnv:kenv`;`phi:kname->num`;`baseRho:num->V`;`prefix:V list`;`pfvs:kexpr list`;`r:source_calls`;
   `p:source_block_shape`;`checkedCtors:((constant_val#num)list)list`;`rd:source_class_read`;
   `checkedMajors:source_target_major list`;`genEnv:kenv`;`MAP cv_type(cvs:constant_val list)`;
   `checkedTable:source_nest_ctor_nf list`;`g:source_class_gen`;`delta:num`]SOURCE_CHECKED_CLASS_PARAMETERS_TRANSFER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `source_storedClassParams S next genEnv phi baseRho prefix g rd=
   source_storedClassParams S cval evalEnv phi baseRho prefix g rd` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[FUN_EQ_THM] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S(c_unionTagged(st_core S)c idx value)(source_fittedClassUnion S(LENGTH(source_readClasses rd))
   (source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)
   (source_storedClassParams S next genEnv phi baseRho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd))`
   ASSUME_TAC THENL [REWRITE_TAC[ASSUME `source_storedClassParams S next genEnv phi baseRho prefix g rd=
   source_storedClassParams S cval evalEnv phi baseRho prefix g rd`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(source_nonroot_fit_at_spec SOURCE_POS_K53_INSTALLED_HOLE_TAG
   ["env",`evalEnv:kenv`;"out",`genEnv:kenv`;"b",`owner:num`;"target",`callFrame:num->V`;"target0",`target:num->V`;
    "prog",`ownerProg:source_nest_hole list`;"roots",`leafRoots:source_pos_tree list`;"ys",`openedVars:kexpr list`;
    "rho",`baseRho:num->V`;"fields",`generatedValues:V list`;"y",`value:V`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(source_nonroot_fit_at_spec SOURCE_POS_EXECUTED_TAG_TRANSFER
   ["env",`evalEnv:kenv`;"out",`genEnv:kenv`;"b",`owner:num`;"rho",`baseRho:num->V`;
    "data",`source_storedClassData(APPEND blocks[current])g rd`;
    "levels",`source_storedClassLevels(APPEND blocks[current])g rd phi`;
    "member",`source_storedClassMember(APPEND blocks[current])g rd`;"compareEnv",`genEnv:kenv`;
    "tys",`MAP cv_type(cvs:constant_val list)`;"majors",`source_storedClassMajor g rd`;
    "y",`value:V`;"u",`c_unionTagged(st_core S)c idx value`;"vars",`pfvs:kexpr list`;
    "ctors",`checkedCtors:((constant_val#num)list)list`;"ms",`checkedMajors:source_target_major list`;
    "tbl",`checkedTable:source_nest_ctor_nf list`;"extra",`delta:num`;"j",`rootJ:source_pos_judgement`;
    "roots",`forest:source_pos_tree list`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(fun th->MP_TAC(fst(EQ_IMP_RULE th))) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC]] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_POS_NONROOT_TYPED_OWNER_FIT_AT)))SOURCE_POS_NONROOT_TYPED_OWNER_FIT_AT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `source_posLevels blocks current rows phi owner=Level_substFn phi(source_lfpLparams D)ls /\
   source_posTrueFrame S cval evalEnv phi ctx rows initial dt target owner=source_groupKeyFrame S cval evalEnv phi hi ds reference`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_POS_LEVELS;SOURCE_POS_TRUE_FRAME;SOURCE_POS_ANCESTOR;ASSUME `~(owner=0)`;
     GSYM(ASSUME `D=source_posDatum blocks current rows owner`);
     GSYM(ASSUME `(node:source_pos_tree)=source_posIndexedNode rows owner`);
     GSYM(ASSUME `ownerProg=source_posAnc node`);GSYM(ASSUME `ls=source_keyLevels(source_posKey node)`);
     GSYM(ASSUME `ds=source_keyArgs(source_posKey node)`);GSYM(ASSUME `hi=source_hiAt ctx(LENGTH(ownerProg:source_nest_hole list))`);
     GSYM(ASSUME `reference=source_posReadback S cval evalEnv phi ctx ownerProg dt target`)];ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_POS_NONROOT_EXECUTED_DESCENT_AT)))SOURCE_POS_NONROOT_EXECUTED_DESCENT_AT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
   REWRITE_TAC[ASSUME `source_posLevels blocks current rows phi owner=Level_substFn phi(source_lfpLparams D)ls`;
    ASSUME `source_posTrueFrame S cval evalEnv phi ctx rows initial dt target owner=source_groupKeyFrame S cval evalEnv phi hi ds reference`] THEN
   FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_positivity_installed_nonroot_predecessor_theorems=[
 "SOURCE_POS_INSTALLED_NONROOT_PREDECESSOR",SOURCE_POS_INSTALLED_NONROOT_PREDECESSOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTALLED NONROOT PREDECESSOR VERIFIED] %s\n%!" name)source_positivity_installed_nonroot_predecessor_theorems;;
