(* The transport relation is directed from an actual admissible assignment
   to the true assignment; arbitrary admissible assignments are not ordered. *)
open Con_leche;;
open Source_hole_frames;;
open Source_hole_spines;;
open Source_occurrence_monotone;;
open Source_positivity_ambient_hole_transport;;
open Source_positivity_admissible_values;;
open Source_positivity_ambient_values;;
let SOURCE_POS_AMBIENT_FORWARD_REL = new_definition
 `source_posAmbientForwardRel S cval env phi rootPhi ctx base blocks current rows params dt target b G sigma tau <=>
   source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows params dt target b G sigma /\
   tau=source_posReadback S cval env phi ctx(source_posAncestor rows b)dt target`;;
let SOURCE_POS_AMBIENT_FORWARD_AGREES = prove
 (`!S cval env phi rootPhi ctx base blocks current rows params dt target b G.
   source_agreesOff(source_posAmbientForwardRel S cval env phi rootPhi ctx base blocks current rows params dt target b G)
    (source_closedHoles(source_hiAt ctx(LENGTH(source_posAncestor rows b)))(source_ctxNumParams ctx)
     (source_hiAt ctx(LENGTH(source_posAncestor rows b))))`,
  REWRITE_TAC[SOURCE_AGREES_OFF;SOURCE_POS_AMBIENT_FORWARD_REL;SOURCE_POS_AMBIENT_ADMISSIBLE_VALUES] THEN MESON_TAC[]);;
let SOURCE_POS_AMBIENT_FORWARD_CONTEXT = prove
 (`!S cval env phi rootPhi ctx base blocks current rows params dt target b G sigma tau.
   GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAncestor rows b)base))phi
    (source_posReadback S cval env phi ctx(source_posAncestor rows b)dt target) /\
   source_posAmbientForwardRel S cval env phi rootPhi ctx base blocks current rows params dt target b G sigma tau ==>
   GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAncestor rows b)base))phi sigma /\
   GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAncestor rows b)base))phi tau`,
  REWRITE_TAC[SOURCE_POS_AMBIENT_FORWARD_REL;SOURCE_POS_AMBIENT_ADMISSIBLE_VALUES] THEN MESON_TAC[]);;
let SOURCE_POS_AMBIENT_FORWARD_OCC_MONO = prove
 (`!S cval env phi rootPhi ctx base blocks current roots rows params dt target b G.
   SetTheory S /\ source_posAmbientHoleModel S cval env phi rootPhi ctx blocks current roots rows params dt target b /\
   (!owner m idx z. G owner m idx z ==>
    st_mem S z(st_app S(source_lfpCarrier S(source_posDatum blocks current rows owner)(source_posAmbientLevels blocks current rows phi rootPhi owner)
     (source_posTrueFrame S cval env phi ctx rows params dt target owner)m)idx)) ==>
   source_occMono S(source_closedOccurrence ctx(source_posAncestor rows b)(source_hiAt ctx(LENGTH(source_posAncestor rows b))))
    (source_posAmbientForwardRel S cval env phi rootPhi ctx base blocks current rows params dt target b G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_OCC_MONO] THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`n:num`] THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_HOLE_ON;SOURCE_POS_AMBIENT_FORWARD_REL] THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`tau:num->V`] THEN STRIP_TAC THEN
  X_GEN_TAC `vs:V list` THEN DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_SUBSET_V] THEN
  X_GEN_TAC `y:V` THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rootPhi:kname->num`;`ctx:source_nest_ctx`;`base:kexpr list`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`roots:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`;
   `params:num->V`;`dt:num`;`target:num->V`;`b:num`;`G:num->num->V->V->bool`;`sigma:num->V`;`i:num`;`vs:V list`;`y:V`]
    SOURCE_POS_AMBIENT_MODEL_BELOW) THEN ASM_REWRITE_TAC[]);;
let source_positivity_ambient_forward_relation_theorems=[
 "SOURCE_POS_AMBIENT_FORWARD_AGREES",SOURCE_POS_AMBIENT_FORWARD_AGREES;
 "SOURCE_POS_AMBIENT_FORWARD_CONTEXT",SOURCE_POS_AMBIENT_FORWARD_CONTEXT;
 "SOURCE_POS_AMBIENT_FORWARD_OCC_MONO",SOURCE_POS_AMBIENT_FORWARD_OCC_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT FORWARD RELATION VERIFIED] %s\n%!" name)source_positivity_ambient_forward_relation_theorems;;
