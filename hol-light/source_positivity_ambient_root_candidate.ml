(* At a root occurrence, every active hole belongs to the current block.
   Its arbitrary typed candidate supplies the added-own law directly. *)
open Con_leche;;
open Source_nest_records;;
open Source_positivity_root_hole_values;;
open Source_positivity_admissible_values;;
open Source_positivity_ambient_values;;
open Source_positivity_selected_datum;;
open Source_positivity_stack_variables;;
open Source_positivity_hole_cases;;
open Source_candidate_hole_admissible;;
open Source_stored_index_base;;
open Source_stored_lfp_data;;
open Source_hole_assignments;;
open Source_member_holes;;
let SOURCE_POS_AMBIENT_ROOT_CANDIDATE_ADMISSIBLE = prove
 (`!S cval env phi rootPhi ctx base blocks current rows initial dt target child X G.
   SetTheory S /\ source_lfpTableShape current /\ source_lfpWidth current=source_lfpMembers current /\
   source_lfpNames current=source_ctxNames ctx /\ source_posAncestor rows child=[] /\
   source_posReadback S cval env phi ctx[]dt target=
     source_lfpFrame S current rootPhi initial(source_lfpCarrier S current rootPhi initial) /\
   GSat S cval env(source_variableContext base)phi(source_lfpFrame S current rootPhi initial X) /\
   c_inTupleSpace(st_core S)(source_lfpLevel current rootPhi)(source_lfpWidth current)
    (source_lfpIndexSpace S current rootPhi initial)X ==>
   source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target child
    (c_nestAddOwn(st_core S)G 0(source_lfpWidth current)(source_lfpIndexSpace S current rootPhi initial)X)
    (source_lfpFrame S current rootPhi initial X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_POS_AMBIENT_ADMISSIBLE_VALUES;ASSUME `source_posAncestor rows child=[]`;
   SOURCE_POS_STACK_VARIABLES_NIL;LENGTH] THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ASSUME `source_posReadback S cval env phi ctx[]dt target=
     source_lfpFrame S current rootPhi initial(source_lfpCarrier S current rootPhi initial)`] THEN
    SUBGOAL_THEN `source_hiAt ctx 0=source_ctxNumParams ctx+source_lfpMembers current` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[SOURCE_HI_AT;SOURCE_LFP_MEMBERS;ADD_CLAUSES];ALL_TAC] THEN
    REWRITE_TAC[SOURCE_LFP_FRAME] THEN MATCH_MP_TAC SOURCE_PUSHED_HOLES_AGREE THEN
    REWRITE_TAC[SOURCE_MEMBER_HOLES_LENGTH];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`slot:num`;`h:source_nest_hole`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `slot<source_hiAt ctx 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`ctx:source_nest_ctx`;`[]:source_nest_hole list`;`slot:num`;`h:source_nest_hole`]SOURCE_NEST_HOLE_CASES) THEN
    ASM_REWRITE_TAC[LENGTH;LT] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`current:source_lfp_datum`;`rootPhi:kname->num`;`ctx:source_nest_ctx`;
   `initial:num->V`;`X:num->V`;`slot:num`;`h:source_nest_hole`]SOURCE_POS_ROOT_HOLE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_POS_OWNER_AT;SOURCE_POS_DATUM;SOURCE_POS_AMBIENT_LEVELS;SOURCE_POS_TRUE_FRAME] THEN
  MP_TAC(ISPECL[`S:st_ops`;`current:source_lfp_datum`;`rootPhi:kname->num`;`initial:num->V`;`initial:num->V`;
   `X:num->V`;`0`;`source_lfpMember current(source_keyName(source_holeKey h))`;`G:num->num->V->V->bool`]
   SOURCE_LFP_CANDIDATE_HOLE_ADMISSIBLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_TELE_EQ_REFL] THEN ASM_MESON_TAC[];ASM_REWRITE_TAC[]]);;
let source_positivity_ambient_root_candidate_theorems=["SOURCE_POS_AMBIENT_ROOT_CANDIDATE_ADMISSIBLE",SOURCE_POS_AMBIENT_ROOT_CANDIDATE_ADMISSIBLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT ROOT CANDIDATE VERIFIED] %s\n%!" name)source_positivity_ambient_root_candidate_theorems;;
