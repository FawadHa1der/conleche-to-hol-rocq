(* The concrete finite-forest admissibility predicate. Every semantic
   hole is assigned to its computed owner occurrence and stored member;
   fitting spines use G, while off-domain values remain below readback. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_occurrence_lookup;;
open Source_positivity_hole_owner;;
open Source_positivity_selected_datum;;
open Source_positivity_readback_context;;
open Source_positivity_stack_variables;;
open Source_recursive_occurrence_slots;;
open Source_admissible_carrier_holes;;
open Source_lfp_pinned_clause;;
let SOURCE_POS_ANCESTOR = new_definition
 `source_posAncestor rows b=if b=0 then [] else source_posAnc(source_posIndexedNode rows b)`;;
let SOURCE_POS_LEVELS = new_definition
 `source_posLevels blocks current rows phi b=if b=0 then phi else
   Level_substFn phi(source_lfpLparams(source_posDatum blocks current rows b))
    (source_keyLevels(source_posKey(source_posIndexedNode rows b)))`;;
let SOURCE_POS_TRUE_FRAME = new_definition
 `source_posTrueFrame S cval env phi ctx rows params dt target b=if b=0 then params else
   source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAncestor rows b)))
    (source_keyArgs(source_posKey(source_posIndexedNode rows b)))
    (source_posReadback S cval env phi ctx(source_posAncestor rows b)dt target)`;;
let SOURCE_POS_OWNER_AT = new_definition
 `source_posOwnerAt ctx rows b slot=if slot<source_hiAt ctx 0 then 0 else source_posOwner rows b(slot-source_hiAt ctx 0)`;;
let SOURCE_POS_CLAUSE = new_definition
 `source_posClause S cval env phi ctx blocks current rows params dt target b=
   source_lfpPinnedClause S(source_posDatum blocks current rows b)(source_posLevels blocks current rows phi b)
    (source_lfpIndexSpace S(source_posDatum blocks current rows b)(source_posLevels blocks current rows phi b)
     (source_posTrueFrame S cval env phi ctx rows params dt target b))`;;
let SOURCE_POS_ADMISSIBLE_VALUES = new_definition
 `source_posAdmissibleValues S cval env phi ctx base blocks current rows params dt target b G sigma <=>
   GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAncestor rows b)base))phi sigma /\
   source_agreeOff(source_closedHoles(source_hiAt ctx(LENGTH(source_posAncestor rows b)))(source_ctxNumParams ctx)
    (source_hiAt ctx(LENGTH(source_posAncestor rows b))))sigma
    (source_posReadback S cval env phi ctx(source_posAncestor rows b)dt target) /\
   (!slot h. source_nestHoleAt ctx(source_posAncestor rows b)slot=SOME h ==>
    let owner=source_posOwnerAt ctx rows b slot in
    source_lfpHoleAdmissible S(source_posDatum blocks current rows owner)(source_posLevels blocks current rows phi owner)
     (source_posTrueFrame S cval env phi ctx rows params dt target owner)owner
     (source_lfpMember(source_posDatum blocks current rows owner)(source_keyName(source_holeKey h)))G
     (sigma(source_hiAt ctx(LENGTH(source_posAncestor rows b))-1-slot)))`;;
let SOURCE_POS_NODE_ADMISSIBLE = new_definition
 `source_posNodeAdmissible S cval env phi ctx base blocks current rows params dt target b G rho <=>
   if b=0 then rho=params else ?sigma.
    source_posAdmissibleValues S cval env phi ctx base blocks current rows params dt target b G sigma /\
    rho=source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAncestor rows b)))
     (source_keyArgs(source_posKey(source_posIndexedNode rows b)))sigma`;;
let SOURCE_POS_ADMISSIBLE_VALUES_MONO = prove
 (`!S cval env phi ctx base blocks current rows params dt target b G G' sigma.
   source_posAdmissibleValues S cval env phi ctx base blocks current rows params dt target b G sigma /\
   (!owner m idx y. G owner m idx y ==> G' owner m idx y) ==>
   source_posAdmissibleValues S cval env phi ctx base blocks current rows params dt target b G' sigma`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_ADMISSIBLE_VALUES;LET_DEF;LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_LFP_HOLE_ADMISSIBLE_MONO THEN
  EXISTS_TAC `G:num->num->V->V->bool` THEN ASM_MESON_TAC[]);;
let SOURCE_POS_NODE_ADMISSIBLE_MONO = prove
 (`!S cval env phi ctx base blocks current rows params dt target b G G' rho.
   source_posNodeAdmissible S cval env phi ctx base blocks current rows params dt target b G rho /\
   (!owner m idx y. G owner m idx y ==> G' owner m idx y) ==>
   source_posNodeAdmissible S cval env phi ctx base blocks current rows params dt target b G' rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_NODE_ADMISSIBLE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[SOURCE_POS_ADMISSIBLE_VALUES_MONO]);;
let source_positivity_admissible_values_theorems=[
 "SOURCE_POS_ADMISSIBLE_VALUES_MONO",SOURCE_POS_ADMISSIBLE_VALUES_MONO;
 "SOURCE_POS_NODE_ADMISSIBLE_MONO",SOURCE_POS_NODE_ADMISSIBLE_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY ADMISSIBLE VALUES VERIFIED] %s\n%!" name)source_positivity_admissible_values_theorems;;
