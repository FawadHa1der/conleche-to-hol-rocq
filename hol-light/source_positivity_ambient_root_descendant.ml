(* A root candidate constructs the exact deeper node frame selected by
   an executed named leaf, including a root-level cache occurrence. *)
open Con_leche;;
open Source_positivity_selected_root_occurrence;;
open Source_positivity_ambient_root_candidate;;
open Source_positivity_admissible_values;;
open Source_positivity_ambient_values;;
let SOURCE_POS_AMBIENT_ROOT_DESCENDANT_ADMISSIBLE = prove
 (`!S cval env phi rootPhi r ctx base blocks current roots rows initial dt target u X G.
   SetTheory S /\ source_lfpTableShape current /\ source_lfpWidth current=source_lfpMembers current /\
   source_lfpNames current=source_ctxNames ctx /\
   rows=source_posAnnotateForest roots 1 0 /\
   ALL(source_posNodeFrame r env ctx)(source_posForest roots) /\ MEM u roots /\ source_posOcc u=[] /\
   source_posReadback S cval env phi ctx[]dt target=
     source_lfpFrame S current rootPhi initial(source_lfpCarrier S current rootPhi initial) /\
   GSat S cval env(source_variableContext base)phi(source_lfpFrame S current rootPhi initial X) /\
   c_inTupleSpace(st_core S)(source_lfpLevel current rootPhi)(source_lfpWidth current)
    (source_lfpIndexSpace S current rootPhi initial)X ==>
   ?child. 0<child /\ child<1+LENGTH(source_posForest roots) /\
    source_posIndexedNode rows child=u /\ source_posParent rows child=0 /\
    source_posDepth roots rows 0<source_posDepth roots rows child /\
    source_posAncestor rows child=[] /\ source_posAnc u=[] /\
    source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target child
     (c_nestAddOwn(st_core S)G 0(source_lfpWidth current)(source_lfpIndexSpace S current rootPhi initial)X)
     (source_lfpFrame S current rootPhi initial X) /\
    source_posAmbientNodeAdmissible S cval env phi rootPhi ctx base blocks current rows initial dt target child
     (c_nestAddOwn(st_core S)G 0(source_lfpWidth current)(source_lfpIndexSpace S current rootPhi initial)X)
     (source_groupKeyFrame S cval env phi(source_hiAt ctx 0)(source_keyArgs(source_posKey u))
      (source_lfpFrame S current rootPhi initial X))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`roots:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`;`r:source_calls`;
   `env:kenv`;`ctx:source_nest_ctx`;`u:source_pos_tree`]SOURCE_POS_SELECTED_ROOT_OCCURRENCE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(X_CHOOSE_THEN `child:num` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target child
     (c_nestAddOwn(st_core S)G 0(source_lfpWidth current)(source_lfpIndexSpace S current rootPhi initial)X)
     (source_lfpFrame S current rootPhi initial X)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_AMBIENT_ROOT_CANDIDATE_ADMISSIBLE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  EXISTS_TAC `child:num` THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  SUBGOAL_THEN `~(child=0)` ASSUME_TAC THENL [ASM_MESON_TAC[LT_NZ];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_POS_AMBIENT_NODE_ADMISSIBLE;ASSUME `~(child=0)`] THEN
  EXISTS_TAC `source_lfpFrame S current rootPhi initial X` THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ASSUME `source_posAncestor rows child=[]`;ASSUME `source_posIndexedNode rows child=u`;LENGTH]]);;
let source_positivity_ambient_root_descendant_theorems=[
 "SOURCE_POS_AMBIENT_ROOT_DESCENDANT_ADMISSIBLE",SOURCE_POS_AMBIENT_ROOT_DESCENDANT_ADMISSIBLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT ROOT DESCENDANT VERIFIED] %s\n%!" name)source_positivity_ambient_root_descendant_theorems;;
