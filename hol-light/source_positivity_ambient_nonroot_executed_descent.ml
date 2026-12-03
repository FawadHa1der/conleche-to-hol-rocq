(* Join exact executed IH provenance, a checked caller tag and the typed
   historical owner-index fit into the current-or-inherited predecessor
   branch. This is an intermediate composition, not the graph-kit law. *)
open Con_leche;;
open Source_positivity_admissible_values;;
open Source_positivity_group_owner_image;;
open Source_positivity_k53_candidate_indices_at;;
open Source_checked_class_fit_from_owner;;
open Source_checked_class_tag_indices;;
open Source_positivity_ambient_group_hole_descent;;
open Source_positivity_ambient_values;;
open Source_positivity_graph_relation;;
open Source_admissible_carrier_holes;;
open Source_stored_lfp_state;;
open Source_stored_lfp_data;;
open Source_block_telescope;;
let source_nonroot_descent_at_spec th bindings =
 ISPECL(List.map(fun v->try List.assoc(fst(dest_var v))bindings with Not_found->v)
  (fst(strip_forall(concl th))))th;;
let SOURCE_POS_AMBIENT_NONROOT_EXECUTED_DESCENT = prove
 (`!S cval genEnv evalEnv phi rootPhi r callFrame p pfvs cvs extra ctx blocks current rows initial dt target owner node D m n cv caps
   ownerProg ls ds hi reference vars g rd baseRho prefix generatedValues c idx value major stack d nf leafDepth leaf leafRoots f openDepth field tele majDom walked openedVars result slot ty forest normalEnv caller callerNode callerProg callerUs callerDs grp h base sigma callerParams X G xs candidate indices targetClass actualDepth indexReference values.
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
   source_posAmbientAdmissibleValues S cval evalEnv phi rootPhi ctx base blocks current rows initial dt target caller G sigma /\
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
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(source_posLevels blocks current rows phi owner)
    (source_posTrueFrame S cval evalEnv phi ctx rows initial dt target owner)(source_lfpIndices D m)values /\
   source_posCheckedClassTag S cval evalEnv phi ctx blocks current rows initial dt target
    (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval evalEnv phi baseRho prefix g rd)
    (source_storedClassMember(APPEND blocks[current])g rd)r genEnv p(MAP cv_type cvs)(source_storedClassMajor g rd)
    owner m idx value(c_unionTagged(st_core S)c idx value) ==>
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
  MP_TAC(source_nonroot_descent_at_spec SOURCE_POS_GROUP_HOLE_OWNER_IMAGE
   ["ts",`forest:source_pos_tree list`;"env",`normalEnv:kenv`;"b",`caller:num`;"t",`callerNode:source_pos_tree`;
    "prog",`callerProg:source_nest_hole list`;"us",`callerUs:klevel list`;"ds",`callerDs:kexpr list`;"dt",`openDepth:num`]) THEN
  REWRITE_TAC[GSYM(ASSUME `stack=source_posGroupStack ctx callerProg callerUs callerDs(grp:(kname#kexpr)list)`)] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[GSYM(ASSUME `(node:source_pos_tree)=source_posIndexedNode rows owner`);GSYM(ASSUME `ownerProg=source_posAnc node`);
    GSYM(ASSUME `ls=source_keyLevels(source_posKey node)`);GSYM(ASSUME `ds=source_keyArgs(source_posKey node)`);
    GSYM(ASSUME `n=source_keyName(source_holeKey h)`)] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `source_lfpFormerSyntax D evalEnv /\ source_lfpWidth D=source_lfpMembers D` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_lfpFormerRecord S D evalEnv cval`) THEN REWRITE_TAC[SOURCE_LFP_FORMER_RECORD] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `m<source_lfpMembers D` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_LFP_MEMBERS] THEN MP_TAC(ASSUME `source_nthOption(source_lfpNames D)m=SOME n`) THEN
    MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  MP_TAC(source_nonroot_descent_at_spec SOURCE_POS_CHECKED_CLASS_TAG_FIT_FROM_OWNER
   ["env",`evalEnv:kenv`;"count",`LENGTH(source_readClasses rd)`;"data",`source_storedClassData(APPEND blocks[current])g rd`;
    "levels",`source_storedClassLevels(APPEND blocks[current])g rd phi`;
    "params",`source_storedClassParams S cval evalEnv phi baseRho prefix g rd`;
    "member",`source_storedClassMember(APPEND blocks[current])g rd`;"compareEnv",`genEnv:kenv`;
    "tys",`MAP cv_type(cvs:constant_val list)`;"majors",`source_storedClassMajor g rd`;"b",`owner:num`;"y",`value:V`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[GSYM(ASSUME `D=source_posDatum blocks current rows owner`)] THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC] THEN
  MP_TAC(source_nonroot_descent_at_spec SOURCE_POS_CHECKED_CLASS_TAG_INDEX_FIT
   ["count",`LENGTH(source_readClasses rd)`;"data",`source_storedClassData(APPEND blocks[current])g rd`;
    "levels",`source_storedClassLevels(APPEND blocks[current])g rd phi`;
    "params",`source_storedClassParams S cval evalEnv phi baseRho prefix g rd`;
    "member",`source_storedClassMember(APPEND blocks[current])g rd`;"compareEnv",`genEnv:kenv`;"env",`evalEnv:kenv`;
    "tys",`MAP cv_type(cvs:constant_val list)`;"majors",`source_storedClassMajor g rd`;"b",`owner:num`;"y",`value:V`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[GSYM(ASSUME `D=source_posDatum blocks current rows owner`)] THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `idx=source_tupW S(source_lfpIndexLevel(source_posDatum blocks current rows owner)
    (source_posLevels blocks current rows phi owner)m)values` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `source_classPoint S(source_storedClassData(APPEND blocks[current])g rd)
      (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassMember(APPEND blocks[current])g rd)c values` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(source_nonroot_descent_at_spec SOURCE_POS_K53_HOLE_IH_INDICES_AT
   ["env",`genEnv:kenv`;"prog",`stack:source_nest_hole list`;"dt",`openDepth:num`;"roots",`leafRoots:source_pos_tree list`;
    "ys",`openedVars:kexpr list`;"t",`targetClass:num`;"tys",`MAP cv_type(cvs:constant_val list)`;
    "depth",`actualDepth:num`;"target",`callFrame:num->V`;"rho",`indexReference:num->V`;
    "holeName",`n:kname`;"holeLevels",`ls:klevel list`;"saved",`MAP(source_replaceFVars(source_nestHoleImg ctx ownerProg))(ds:kexpr list)`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REWRITE_TAC[LENGTH_MAP] THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[GSYM(ASSUME `values=MAP(\a. interp S cval evalEnv(source_readAt actualDepth a)phi callFrame)indices`)] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `source_posAncestor rows caller=callerProg` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_POS_ANCESTOR;GSYM(ASSUME `(callerNode:source_pos_tree)=source_posIndexedNode rows caller`);
     GSYM(ASSUME `callerProg=source_posAnc callerNode`)] THEN
    SUBGOAL_THEN `~(caller=0)` ASSUME_TAC THENL
     [MP_TAC(ASSUME `1<=caller`) THEN MESON_TAC[LE_1];ASM_REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `~(caller=0)` ASSUME_TAC THENL [MP_TAC(ASSUME `1<=caller`) THEN MESON_TAC[LE_1];ALL_TAC] THEN
  MP_TAC(source_nonroot_descent_at_spec SOURCE_POS_AMBIENT_GROUP_HOLE_DESCENT
   ["env",`evalEnv:kenv`;"b",`caller:num`;"prog",`callerProg:source_nest_hole list`;"us",`callerUs:klevel list`;"ds",`callerDs:kexpr list`;
    "params",`callerParams:num->V`;"d",`leafDepth:num`;"indices",`values:V list`;"y",`value:V`]) THEN
  REWRITE_TAC[
   MATCH_MP(SPECL[`blocks:source_lfp_datum list`;`current:source_lfp_datum`;`rows:(source_pos_tree#num#num)list`;
    `phi:kname->num`;`rootPhi:kname->num`;`caller:num`]SOURCE_POS_AMBIENT_LEVELS_NONROOT)(ASSUME `~(caller=0)`);
   MATCH_MP(SPECL[`blocks:source_lfp_datum list`;`current:source_lfp_datum`;`rows:(source_pos_tree#num#num)list`;
    `phi:kname->num`;`rootPhi:kname->num`;`owner:num`]SOURCE_POS_AMBIENT_LEVELS_NONROOT)(ASSUME `~(owner=0)`)] THEN
  REWRITE_TAC[GSYM(ASSUME `stack=source_posGroupStack ctx callerProg callerUs callerDs(grp:(kname#kexpr)list)`)] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[GSYM(ASSUME `D=source_posDatum blocks current rows owner`);GSYM(ASSUME `n=source_keyName(source_holeKey h)`)] THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[LET_DEF;LET_END_DEF;GSYM(ASSUME `idx=source_tupW S(source_lfpIndexLevel(source_posDatum blocks current rows owner)
     (source_posLevels blocks current rows phi owner)m)values`)] THEN DISCH_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REWRITE_TAC[GSYM(ASSUME `D=source_posDatum blocks current rows owner`);ASSUME `source_lfpWidth D=source_lfpMembers D`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ASSUME `idx=source_tupW S(source_lfpIndexLevel(source_posDatum blocks current rows owner)
     (source_posLevels blocks current rows phi owner)m)values`] THEN
    MATCH_MP_TAC SOURCE_LFP_FITTED_INDEX_MEMBER THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ASSUME `G owner m idx value \/
     (owner=caller /\ m<source_lfpWidth(source_posDatum blocks current rows caller) /\
      st_mem S idx(source_lfpIndexSpace S(source_posDatum blocks current rows caller)(source_posLevels blocks current rows phi caller)
       (source_posTrueFrame S cval evalEnv phi ctx rows initial dt target caller)m) /\ st_mem S value(st_app S(X m)idx))`) THEN MESON_TAC[]]);;
let source_positivity_ambient_nonroot_executed_descent_theorems=["SOURCE_POS_AMBIENT_NONROOT_EXECUTED_DESCENT",SOURCE_POS_AMBIENT_NONROOT_EXECUTED_DESCENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT NONROOT EXECUTED DESCENT AT VERIFIED] %s\n%!" name)source_positivity_ambient_nonroot_executed_descent_theorems;;
