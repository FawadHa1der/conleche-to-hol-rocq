(* Actual K.53 and IH execution supplies the same index vector in the
   historical interpretation used to type current and inherited holes.
   Constructor generation remains in its separate actual environment. *)
open Con_leche;;
open Source_positivity_admissible_values;;
open Source_positivity_group_owner_image;;
open Source_positivity_k53_candidate_indices_at;;
open Source_positivity_current_typed_indices;;
open Source_positivity_owner_typed_indices;;
open Source_positivity_ambient_values;;
open Source_positivity_owner_frame;;
open Source_positivity_group_holes;;
open Source_positivity_hole_cases;;
open Source_positivity_stack_variables;;
open Source_positivity_instantiated_derivation;;
open Source_stored_group_values;;
open Source_stored_lfp_state;;
open Source_stored_lfp_data;;
open Source_member_holes;;
open Source_parameter_key_context;;
open Source_hole_spines;;
open Source_nest_records;;
open Source_block_telescope;;
let source_nonroot_fit_at_spec th bindings =
 ISPECL(List.map(fun v->try List.assoc(fst(dest_var v))bindings with Not_found->v)
  (fst(strip_forall(concl th))))th;;
let SOURCE_POS_AMBIENT_NONROOT_TYPED_OWNER_FIT = prove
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
   source_envScoped evalEnv /\ source_ctxFind ctx=Env_find evalEnv /\ LENGTH base=source_hiAt ctx 0 /\
   source_boundVariables(source_posStackVariables ctx callerProg base) /\ source_posInstNode ctx node /\
   source_framedTypeAt S cval evalEnv phi candidate leafDepth leaf  ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)ls)
    (source_groupKeyFrame S cval evalEnv phi hi ds reference)(source_lfpIndices D m)values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(source_nonroot_fit_at_spec SOURCE_POS_GROUP_HOLE_OWNER_IMAGE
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
  MP_TAC(source_nonroot_fit_at_spec SOURCE_POS_K53_HOLE_IH_INDICES_AT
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
  SUBGOAL_THEN `source_posLevels blocks current rows phi owner=Level_substFn phi(source_lfpLparams D)ls /\
   source_posTrueFrame S cval evalEnv phi ctx rows initial dt target owner=source_groupKeyFrame S cval evalEnv phi hi ds reference`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_POS_LEVELS;SOURCE_POS_TRUE_FRAME;SOURCE_POS_ANCESTOR;ASSUME `~(owner=0)`;
     GSYM(ASSUME `D=source_posDatum blocks current rows owner`);
     GSYM(ASSUME `(node:source_pos_tree)=source_posIndexedNode rows owner`);
     GSYM(ASSUME `ownerProg=source_posAnc node`);GSYM(ASSUME `ls=source_keyLevels(source_posKey node)`);
     GSYM(ASSUME `ds=source_keyArgs(source_posKey node)`);GSYM(ASSUME `hi=source_hiAt ctx(LENGTH(ownerProg:source_nest_hole list))`);
     GSYM(ASSUME `reference=source_posReadback S cval evalEnv phi ctx ownerProg dt target`)];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(ds:kexpr list)=LENGTH(source_lfpParams D)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_lfpKeyContextAt S D evalEnv cval phi ls ds hi vars reference`) THEN
    REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT_AT] THEN MESON_TAC[SOURCE_SPINE_FIT_LENGTH;LENGTH_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)ls)
    (source_groupKeyFrame S cval evalEnv phi hi ds reference)(source_lfpIndices D m)values` ASSUME_TAC THENL
   [ASM_CASES_TAC `slot<source_hiAt ctx(LENGTH(callerProg:source_nest_hole list))` THENL
     [SUBGOAL_THEN `owner=source_posOwnerAt ctx (rows:(source_pos_tree#num#num)list) caller slot` ASSUME_TAC THENL
       [ACCEPT_TAC(REWRITE_RULE[ASSUME `slot<source_hiAt ctx(LENGTH(callerProg:source_nest_hole list))`]
         (ASSUME `owner=(if slot<source_hiAt ctx(LENGTH(callerProg:source_nest_hole list)) then source_posOwnerAt ctx (rows:(source_pos_tree#num#num)list) caller slot else caller)`));ALL_TAC] THEN
      SUBGOAL_THEN `~(slot<source_hiAt ctx 0)` ASSUME_TAC THENL
       [DISCH_TAC THEN MP_TAC(REWRITE_RULE[SOURCE_POS_OWNER_AT;ASSUME `slot<source_hiAt ctx 0`]
         (ASSUME `owner=source_posOwnerAt ctx (rows:(source_pos_tree#num#num)list) caller slot`)) THEN REWRITE_TAC[ASSUME `~(owner=0)`];ALL_TAC] THEN
      SUBGOAL_THEN `source_nestHoleAt ctx callerProg slot=SOME h` ASSUME_TAC THENL
       [MP_TAC(ISPECL[`ctx:source_nest_ctx`;`callerProg:source_nest_hole list`;`callerUs:klevel list`;`callerDs:kexpr list`;
         `grp:(kname#kexpr)list`;`slot:num`]SOURCE_POS_GROUP_OLD_HOLE) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(fun th->REWRITE_TAC[GSYM th;
         GSYM(ASSUME `stack=source_posGroupStack ctx callerProg callerUs callerDs(grp:(kname#kexpr)list)`)]) THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
      MP_TAC(SPECL[`ctx:source_nest_ctx`;`callerProg:source_nest_hole list`;`slot:num`;`h:source_nest_hole`]SOURCE_NEST_HOLE_CASES) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[ASSUME `~(slot<source_hiAt ctx 0)`] THEN
       DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)] THEN
      SUBGOAL_THEN `owner=source_posOwner (rows:(source_pos_tree#num#num)list) caller i` ASSUME_TAC THENL
       [REWRITE_TAC[ASSUME `owner=source_posOwnerAt ctx (rows:(source_pos_tree#num#num)list) caller slot`;SOURCE_POS_OWNER_AT;
         ASSUME `~(slot<source_hiAt ctx 0)`;ASSUME `slot=source_hiAt ctx 0+i`;ADD_SUB2];ALL_TAC] THEN
      SUBGOAL_THEN `source_posOwnerOrigin forest ctx rows caller i owner` ASSUME_TAC THENL
       [REWRITE_TAC[ASSUME `owner=source_posOwner (rows:(source_pos_tree#num#num)list) caller i`] THEN
        MATCH_MP_TAC SOURCE_POS_OWNER_FRAME THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`normalEnv:kenv`] THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        REWRITE_TAC[GSYM(ASSUME `(callerNode:source_pos_tree)=source_posIndexedNode rows caller`);
         GSYM(ASSUME `callerProg=source_posAnc callerNode`)] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
      MP_TAC(ASSUME `source_posAmbientAdmissibleValues S cval evalEnv phi rootPhi ctx base blocks current rows initial dt target caller G sigma`) THEN
      REWRITE_TAC[SOURCE_POS_AMBIENT_ADMISSIBLE_VALUES;ASSUME `source_posAncestor rows caller=callerProg`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(K ALL_TAC))) THEN
      MP_TAC(source_nonroot_fit_at_spec SOURCE_POS_OWNER_TYPED_INDICES
       ["env",`evalEnv:kenv`;"name",`n:kname`;"depth",`leafDepth:num`;"leafTy",`ty:kexpr`;
        "xs",`APPEND(source_lfpGroupValues S(source_posDatum blocks current rows caller)
          (source_posLevels blocks current rows phi caller)callerParams X grp)(xs:V list)`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        TRY(REWRITE_TAC[GSYM(ASSUME `(callerNode:source_pos_tree)=source_posIndexedNode rows caller`)] THEN FIRST_ASSUM ACCEPT_TAC) THEN
        TRY(REWRITE_TAC[GSYM(ASSUME `slot=source_hiAt ctx 0+i`)] THEN FIRST_ASSUM ACCEPT_TAC) THEN
        REWRITE_TAC[LENGTH_APPEND;SOURCE_LFP_GROUP_VALUES_LENGTH;SOURCE_CONS_VALUES_APPEND;ADD_ASSOC] THEN
        FIRST_ASSUM(fun th->ACCEPT_TAC(REWRITE_RULE[ADD_ASSOC]th));
        DISCH_THEN ACCEPT_TAC];
      SUBGOAL_THEN `(owner:num)=caller` ASSUME_TAC THENL
       [ACCEPT_TAC(REWRITE_RULE[ASSUME `~(slot<source_hiAt ctx(LENGTH(callerProg:source_nest_hole list)))`]
         (ASSUME `owner=(if slot<source_hiAt ctx(LENGTH(callerProg:source_nest_hole list)) then source_posOwnerAt ctx (rows:(source_pos_tree#num#num)list) caller slot else caller)`));ALL_TAC] THEN
      SUBGOAL_THEN `source_posDatum blocks current rows caller=D /\ (callerDs:kexpr list)=ds` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [REWRITE_TAC[GSYM(ASSUME `(owner:num)=caller`);GSYM(ASSUME `D=source_posDatum blocks current rows owner`)];
          REWRITE_TAC[ASSUME `callerDs=source_keyArgs(source_posKey callerNode)`;
           ASSUME `ds=source_keyArgs(source_posKey node)`;ASSUME `(callerNode:source_pos_tree)=source_posIndexedNode rows caller`;
           ASSUME `(node:source_pos_tree)=source_posIndexedNode rows owner`;ASSUME `(owner:num)=caller`]];ALL_TAC] THEN
      MP_TAC(source_nonroot_fit_at_spec SOURCE_POS_CURRENT_TYPED_INDICES
       ["env",`evalEnv:kenv`;"levels",`source_posLevels blocks current rows phi caller`;
        "trueFrame",`source_posTrueFrame S cval evalEnv phi ctx rows initial dt target caller`;
        "params",`callerParams:num->V`;"prog",`callerProg:source_nest_hole list`;"us",`callerUs:klevel list`;
        "ds",`callerDs:kexpr list`;"d",`leafDepth:num`;"roots",`leafRoots:source_pos_tree list`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        TRY(FIRST_ASSUM(fun th->ACCEPT_TAC(REWRITE_RULE[ASSUME `source_posDatum blocks current rows caller=D`]th))) THEN
        REWRITE_TAC[ASSUME `(callerDs:kexpr list)=ds`;GSYM(ASSUME `n=source_keyName(source_holeKey h)`)] THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[GSYM(ASSUME `(owner:num)=caller`);
         ASSUME `source_posLevels blocks current rows phi owner=Level_substFn phi(source_lfpLparams D)ls`;
         ASSUME `source_posTrueFrame S cval evalEnv phi ctx rows initial dt target owner=source_groupKeyFrame S cval evalEnv phi hi ds reference`] THEN
        DISCH_THEN ACCEPT_TAC]];ALL_TAC] THEN
  FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_ambient_nonroot_typed_owner_fit_theorems=["SOURCE_POS_AMBIENT_NONROOT_TYPED_OWNER_FIT",SOURCE_POS_AMBIENT_NONROOT_TYPED_OWNER_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT NONROOT TYPED OWNER FIT AT VERIFIED] %s\n%!" name)source_positivity_ambient_nonroot_typed_owner_fit_theorems;;
