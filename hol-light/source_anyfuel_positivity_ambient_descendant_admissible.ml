(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Set_model_nested_kit;;
open Source_anyfuel_positivity_ambient_forest_child_admissible;;
open Source_anyfuel_prefix;;
open Source_positivity_ambient_reset_admissible;;
open Source_positivity_ambient_values;;
open Source_positivity_bound_certificate;;
open Source_positivity_certified_forest;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_selected_child_occurrence;;

let SOURCE_ANYFUEL_POS_AMBIENT_DESCENDANT_ADMISSIBLE = prove
 (`!S env cval phi rootPhi mode anyFuel blocks current ctx tbl base roots rows initial dt target b u t D sigma X G.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!k. source_callsSound S cval env phi(source_pureKnot mode k)) /\
   source_lfpFormerRecords S env cval(APPEND blocks[current]) /\
   source_lfpStoredRecords S env cval blocks /\ source_posExpansionScope env blocks(source_ctxNames ctx) /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   ALL(source_posPositiveContainerKey ctx)(source_posForest roots) /\
   source_lfpConstructorCoverage S env blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage env cval blocks /\ source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_ctxFind ctx=Env_find env /\ source_lfpNames current=source_ctxNames ctx /\ LENGTH base=source_hiAt ctx 0 /\
   source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx tbl base roots /\
   ALL(source_posLeafKey ctx)(source_posForest roots) /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   GSat S cval env(source_variableContext base)phi(source_posReadback S cval env phi ctx[]dt target) /\
   rows=source_posAnnotateForest roots 1 0 /\ 1<=b /\ b<1+LENGTH(source_posForest roots) /\
   t=source_posIndexedNode rows b /\ D=source_posDatum blocks current rows b /\
   MEM u(source_posKids t) /\
   source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target b G sigma /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(source_posLevels blocks current rows phi b))(source_lfpWidth D)
    (source_lfpIndexSpace S D(source_posLevels blocks current rows phi b)
     (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))sigma))X ==>
   ?child tau. b<child /\ child<1+LENGTH(source_posForest roots) /\
    source_posIndexedNode rows child=u /\ source_posParent rows child=b /\
    source_posDepth roots rows b<source_posDepth roots rows child /\
    tau=(if source_posAncestor rows child=[] then source_dropFrame(LENGTH(source_posAncestor rows b))sigma else
     source_consValues(source_lfpGroupValues S D(source_posLevels blocks current rows phi b)
      (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))sigma)
      X(source_posGroup t))sigma) /\
    source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target child
     (c_nestAddOwn(st_core S)G b(source_lfpWidth D)
      (source_lfpIndexSpace S D(source_posLevels blocks current rows phi b)
       (source_posTrueFrame S cval env phi ctx rows initial dt target b))X)tau /\
    source_posAmbientNodeAdmissible S cval env phi rootPhi ctx base blocks current rows initial dt target child
     (c_nestAddOwn(st_core S)G b(source_lfpWidth D)
      (source_lfpIndexSpace S D(source_posLevels blocks current rows phi b)
       (source_posTrueFrame S cval env phi ctx rows initial dt target b))X)
     (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAncestor rows child)))
       (source_keyArgs(source_posKey u))tau)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_posNodeFrame(source_pureKnot mode anyFuel)env ctx)(source_posForest roots)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx tbl base roots`) THEN
    REWRITE_TAC[SOURCE_POS_BOUND_CERTIFIED_FOREST;SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(ISPECL[`roots:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`;`source_pureKnot mode anyFuel`;
   `env:kenv`;`ctx:source_nest_ctx`;`b:num`;`u:source_pos_tree`]SOURCE_POS_SELECTED_CHILD_OCCURRENCE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];DISCH_THEN(X_CHOOSE_THEN `child:num` ASSUME_TAC)] THEN
  SUBGOAL_THEN `b<child /\ child<1+LENGTH(source_posForest roots) /\ source_posIndexedNode rows child=u /\
   source_posParent rows child=b /\ source_posDepth roots rows b<source_posDepth roots rows child /\ ~(child=0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LE_1;LT];ALL_TAC] THEN
  SUBGOAL_THEN `?tau. tau=(if source_posAncestor rows child=[] then source_dropFrame(LENGTH(source_posAncestor rows b))sigma else
     source_consValues(source_lfpGroupValues S D(source_posLevels blocks current rows phi b)
      (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))sigma)
      X(source_posGroup t))sigma) /\ source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target child
     (c_nestAddOwn(st_core S)G b(source_lfpWidth D)
      (source_lfpIndexSpace S D(source_posLevels blocks current rows phi b)
       (source_posTrueFrame S cval env phi ctx rows initial dt target b))X)tau`
    (X_CHOOSE_THEN `tau:num->V` STRIP_ASSUME_TAC) THENL
   [ASM_CASES_TAC `source_posAncestor rows child=[]` THENL
     [EXISTS_TAC `source_dropFrame(LENGTH(source_posAncestor rows b))sigma` THEN
      REWRITE_TAC[ASSUME `source_posAncestor rows child=[]`;COND_CLAUSES] THEN
      MATCH_MP_TAC SOURCE_POS_AMBIENT_ADMISSIBLE_VALUES_MONO THEN EXISTS_TAC `G:num->num->V->V->bool` THEN CONJ_TAC THENL
       [MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rootPhi:kname->num`;`ctx:source_nest_ctx`;
         `base:kexpr list`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;`rows:(source_pos_tree#num#num)list`;
         `initial:num->V`;`dt:num`;`target:num->V`;`b:num`;`child:num`;`source_posAncestor rows b`;
         `G:num->num->V->V->bool`;`sigma:num->V`]SOURCE_POS_AMBIENT_RESET_ADMISSIBLE) THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[C_NEST_ADD_OWN] THEN MESON_TAC[]];
      EXISTS_TAC `source_consValues(source_lfpGroupValues S D(source_posLevels blocks current rows phi b)
       (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))sigma)
       X(source_posGroup t))sigma` THEN
      REWRITE_TAC[ASSUME `~(source_posAncestor rows child=[])`;COND_CLAUSES] THEN
      MP_TAC(ISPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`rootPhi:kname->num`;`mode:source_mode`;`anyFuel:num`;
       `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
       `base:kexpr list`;`roots:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`;`initial:num->V`;`dt:num`;
       `target:num->V`;`b:num`;`child:num`;`t:source_pos_tree`;`D:source_lfp_datum`;`sigma:num->V`;`X:num->V`;
       `G:num->num->V->V->bool`]SOURCE_ANYFUEL_POS_AMBIENT_FOREST_CHILD_ADMISSIBLE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];MESON_TAC[]]];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`child:num`;`tau:num->V`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[SOURCE_POS_AMBIENT_NODE_ADMISSIBLE;ASSUME `~(child=0)`] THEN
  EXISTS_TAC `tau:num->V` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[]]);;
let source_anyfuel_positivity_ambient_descendant_admissible_theorems=[
 "SOURCE_ANYFUEL_POS_AMBIENT_DESCENDANT_ADMISSIBLE",SOURCE_ANYFUEL_POS_AMBIENT_DESCENDANT_ADMISSIBLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_positivity_ambient_descendant_admissible_theorems;;
