(* The constructed active-hole model gives the directed HoleRel facts:
   actual full-arity occurrences persist from admissible to true values. *)
open Con_leche;;
open Source_hole_closing;;
open Source_recursive_fields;;
open Source_positivity_ambient_hole_model;;
open Source_positivity_admissible_values;;
open Source_positivity_ambient_values;;
open Source_admissible_carrier_holes;;
open Source_recursive_occurrence_slots;;
open Source_stored_group_values;;
open Source_stored_lfp_data;;
let SOURCE_POS_AMBIENT_MODEL_POINT_FREE = prove
 (`!S cval env phi rootPhi ctx blocks current roots rows params dt target b i vs.
   SetTheory S /\ source_posAmbientHoleModel S cval env phi rootPhi ctx blocks current roots rows params dt target b /\
   ~(Level_eval phi(source_ctxSort ctx)=0) /\
   source_closedOccurrence ctx(source_posAncestor rows b)(source_hiAt ctx(LENGTH(source_posAncestor rows b)))i(LENGTH vs) ==>
   ~st_mem S(st_pt S)(spine_apps S(source_posReadback S cval env phi ctx(source_posAncestor rows b)dt target i)vs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_closedOccurrence ctx(source_posAncestor rows b)(source_hiAt ctx(LENGTH(source_posAncestor rows b)))i(LENGTH(vs:V list))` THEN
  REWRITE_TAC[SOURCE_CLOSED_OCCURRENCE] THEN STRIP_TAC THEN
  (fun g ->
   let reverse = MATCH_MP
    (SPECL[`i:num`;`source_hiAt ctx(LENGTH(source_posAncestor rows b))`]SOURCE_HOLE_REVERSE_INDEX)
    (ASSUME `i<source_hiAt ctx(LENGTH(source_posAncestor rows b))`) in
   let model = SPECL[`source_hiAt ctx(LENGTH(source_posAncestor rows b))-1-i`;`h:source_nest_hole`]
    (REWRITE_RULE[SOURCE_POS_AMBIENT_HOLE_MODEL]
     (ASSUME `source_posAmbientHoleModel S cval env phi rootPhi ctx blocks current roots rows params dt target b`)) in
   STRIP_ASSUME_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF;reverse]
    (MATCH_MP model (ASSUME `source_nestHoleAt ctx(source_posAncestor rows b)
     (source_hiAt ctx(LENGTH(source_posAncestor rows b))-1-i)=SOME h`)))g) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_LFP_HOLE_POINT_FREE THEN
  ASM_SIMP_TAC[SOURCE_LFP_CARRIER_TYPED] THEN ASM_MESON_TAC[]);;
let SOURCE_POS_AMBIENT_MODEL_BELOW = prove
 (`!S cval env phi rootPhi ctx base blocks current roots rows params dt target b G sigma i vs y.
   SetTheory S /\ source_posAmbientHoleModel S cval env phi rootPhi ctx blocks current roots rows params dt target b /\
   source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows params dt target b G sigma /\
   (!owner m idx z. G owner m idx z ==>
    st_mem S z(st_app S(source_lfpCarrier S(source_posDatum blocks current rows owner)(source_posAmbientLevels blocks current rows phi rootPhi owner)
     (source_posTrueFrame S cval env phi ctx rows params dt target owner)m)idx)) /\
   source_closedOccurrence ctx(source_posAncestor rows b)(source_hiAt ctx(LENGTH(source_posAncestor rows b)))i(LENGTH vs) /\
   st_mem S y(spine_apps S(sigma i)vs) ==>
   st_mem S y(spine_apps S(source_posReadback S cval env phi ctx(source_posAncestor rows b)dt target i)vs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_closedOccurrence ctx(source_posAncestor rows b)(source_hiAt ctx(LENGTH(source_posAncestor rows b)))i(LENGTH(vs:V list))` THEN
  REWRITE_TAC[SOURCE_CLOSED_OCCURRENCE] THEN STRIP_TAC THEN
  (fun g ->
   let reverse = MATCH_MP
    (SPECL[`i:num`;`source_hiAt ctx(LENGTH(source_posAncestor rows b))`]SOURCE_HOLE_REVERSE_INDEX)
    (ASSUME `i<source_hiAt ctx(LENGTH(source_posAncestor rows b))`) in
   let model = SPECL[`source_hiAt ctx(LENGTH(source_posAncestor rows b))-1-i`;`h:source_nest_hole`]
    (REWRITE_RULE[SOURCE_POS_AMBIENT_HOLE_MODEL]
     (ASSUME `source_posAmbientHoleModel S cval env phi rootPhi ctx blocks current roots rows params dt target b`)) in
   STRIP_ASSUME_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF;reverse]
    (MATCH_MP model (ASSUME `source_nestHoleAt ctx(source_posAncestor rows b)
     (source_hiAt ctx(LENGTH(source_posAncestor rows b))-1-i)=SOME h`)))g) THEN
  (fun g ->
   let reverse = MATCH_MP
    (SPECL[`i:num`;`source_hiAt ctx(LENGTH(source_posAncestor rows b))`]SOURCE_HOLE_REVERSE_INDEX)
    (ASSUME `i<source_hiAt ctx(LENGTH(source_posAncestor rows b))`) in
   let admissible = CONJUNCT2(CONJUNCT2(REWRITE_RULE[SOURCE_POS_AMBIENT_ADMISSIBLE_VALUES]
    (ASSUME `source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows params dt target b G sigma`))) in
   let value = SPECL[`source_hiAt ctx(LENGTH(source_posAncestor rows b))-1-i`;`h:source_nest_hole`]admissible in
   ASSUME_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF;reverse]
    (MATCH_MP value (ASSUME `source_nestHoleAt ctx(source_posAncestor rows b)
     (source_hiAt ctx(LENGTH(source_posAncestor rows b))-1-i)=SOME h`)))g) THEN
  MP_TAC(SPECL[`S:st_ops`;
   `source_posDatum blocks current rows(source_posOwnerAt ctx rows b(source_hiAt ctx(LENGTH(source_posAncestor rows b))-1-i))`;
   `source_posAmbientLevels blocks current rows phi rootPhi(source_posOwnerAt ctx rows b(source_hiAt ctx(LENGTH(source_posAncestor rows b))-1-i))`;
   `source_posTrueFrame S cval env phi ctx rows params dt target(source_posOwnerAt ctx rows b(source_hiAt ctx(LENGTH(source_posAncestor rows b))-1-i))`;
   `source_posOwnerAt ctx rows b(source_hiAt ctx(LENGTH(source_posAncestor rows b))-1-i)`;
   `source_lfpMember(source_posDatum blocks current rows(source_posOwnerAt ctx rows b(source_hiAt ctx(LENGTH(source_posAncestor rows b))-1-i)))(source_keyName(source_holeKey h))`;
   `G:num->num->V->V->bool`;`(sigma:num->V)i`]SOURCE_LFP_HOLE_ADMISSIBLE_BELOW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL[`vs:V list`;`y:V`]) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_POS_AMBIENT_MODEL_OCCURRENCE_TRANSPORT = prove
 (`!S cval env phi rootPhi ctx base blocks current roots rows params dt target b G sigma occ.
   SetTheory S /\ source_posAmbientHoleModel S cval env phi rootPhi ctx blocks current roots rows params dt target b /\
   source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows params dt target b G sigma /\
   (!owner m idx z. G owner m idx z ==>
    st_mem S z(st_app S(source_lfpCarrier S(source_posDatum blocks current rows owner)(source_posAmbientLevels blocks current rows phi rootPhi owner)
     (source_posTrueFrame S cval env phi ctx rows params dt target owner)m)idx)) /\
   source_occAdm(source_closedOccurrence ctx(source_posAncestor rows b)(source_hiAt ctx(LENGTH(source_posAncestor rows b))))occ /\
   source_occHolds S sigma occ ==>
   source_occHolds S(source_posReadback S cval env phi ctx(source_posAncestor rows b)dt target)occ`,
  REWRITE_TAC[SOURCE_OCC_ADM;SOURCE_OCC_HOLDS] THEN MESON_TAC[SOURCE_POS_AMBIENT_MODEL_BELOW]);;
let source_positivity_ambient_hole_transport_theorems=[
 "SOURCE_POS_AMBIENT_MODEL_POINT_FREE",SOURCE_POS_AMBIENT_MODEL_POINT_FREE;
 "SOURCE_POS_AMBIENT_MODEL_BELOW",SOURCE_POS_AMBIENT_MODEL_BELOW;
 "SOURCE_POS_AMBIENT_MODEL_OCCURRENCE_TRANSPORT",SOURCE_POS_AMBIENT_MODEL_OCCURRENCE_TRANSPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT HOLE TRANSPORT VERIFIED] %s\n%!" name)source_positivity_ambient_hole_transport_theorems;;
