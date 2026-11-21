(* A symmetric relation on the actual admissible readings and the true
   reading. Directed occurrence transport gives its point-free invariant. *)
open Con_leche;;
open Source_positivity_hole_transport;;
open Source_positivity_admissible_values;;
open Source_nested_telescope_context;;
let SOURCE_POS_ADMISSIBLE_REL = new_definition
 `source_posAdmissibleRel S cval env phi ctx base blocks current rows params dt target b G sigma tau <=>
   (source_posAdmissibleValues S cval env phi ctx base blocks current rows params dt target b G sigma \/
    sigma=source_posReadback S cval env phi ctx(source_posAncestor rows b)dt target) /\
   (source_posAdmissibleValues S cval env phi ctx base blocks current rows params dt target b G tau \/
    tau=source_posReadback S cval env phi ctx(source_posAncestor rows b)dt target)`;;
let SOURCE_POS_ADMISSIBLE_REL_TRUE = prove
 (`!S cval env phi ctx base blocks current rows params dt target b G sigma.
   source_posAdmissibleValues S cval env phi ctx base blocks current rows params dt target b G sigma ==>
   source_posAdmissibleRel S cval env phi ctx base blocks current rows params dt target b G sigma
    (source_posReadback S cval env phi ctx(source_posAncestor rows b)dt target) /\
   source_posAdmissibleRel S cval env phi ctx base blocks current rows params dt target b G sigma sigma`,
  REWRITE_TAC[SOURCE_POS_ADMISSIBLE_REL] THEN MESON_TAC[]);;
let SOURCE_POS_ADMISSIBLE_REL_POINT_FREE = prove
 (`!S cval env phi ctx base blocks current roots rows params dt target b G.
   SetTheory S /\ source_posHoleModel S cval env phi ctx blocks current roots rows params dt target b /\
   ~(Level_eval phi(source_ctxSort ctx)=0) /\
   (!owner m idx z. G owner m idx z ==>
    st_mem S z(st_app S(source_lfpCarrier S(source_posDatum blocks current rows owner)(source_posLevels blocks current rows phi owner)
     (source_posTrueFrame S cval env phi ctx rows params dt target owner)m)idx)) ==>
   source_occPtFree S(source_closedOccurrence ctx(source_posAncestor rows b)(source_hiAt ctx(LENGTH(source_posAncestor rows b))))
    (source_posAdmissibleRel S cval env phi ctx base blocks current rows params dt target b G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_OCC_PT_FREE] THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`tau:num->V`] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`vs:V list`] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`roots:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`;
   `params:num->V`;`dt:num`;`target:num->V`;`b:num`;`i:num`;`vs:V list`]SOURCE_POS_MODEL_POINT_FREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;`base:kexpr list`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`roots:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`;
   `params:num->V`;`dt:num`;`target:num->V`;`b:num`;`G:num->num->V->V->bool`;`sigma:num->V`;`i:num`;`vs:V list`;`st_pt S`]
    SOURCE_POS_MODEL_BELOW) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_posAdmissibleRel S cval env phi ctx base blocks current rows params dt target b G sigma tau` THEN
  REWRITE_TAC[SOURCE_POS_ADMISSIBLE_REL] THEN ASM_MESON_TAC[]);;
let SOURCE_POS_ADMISSIBLE_REL_FRAME = prove
 (`!S cval env phi ctx base blocks current roots rows params dt target b G.
   SetTheory S /\ source_posHoleModel S cval env phi ctx blocks current roots rows params dt target b /\
   (!owner m idx z. G owner m idx z ==>
    st_mem S z(st_app S(source_lfpCarrier S(source_posDatum blocks current rows owner)(source_posLevels blocks current rows phi owner)
     (source_posTrueFrame S cval env phi ctx rows params dt target owner)m)idx)) ==>
   source_nestedRelationFrame S ctx(Level_eval phi(source_ctxSort ctx))(source_posAncestor rows b)
    (source_hiAt ctx(LENGTH(source_posAncestor rows b)))
    (source_posAdmissibleRel S cval env phi ctx base blocks current rows params dt target b G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_NESTED_RELATION_FRAME;LE_REFL] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_AGREES_OFF;SOURCE_AGREE_OFF;SOURCE_POS_ADMISSIBLE_REL;SOURCE_POS_ADMISSIBLE_VALUES] THEN MESON_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC SOURCE_POS_ADMISSIBLE_REL_POINT_FREE THEN EXISTS_TAC `roots:source_pos_tree list` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_POS_ADMISSIBLE_REL] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_POS_ADMISSIBLE_REL] THEN MESON_TAC[]]);;
let SOURCE_POS_ADMISSIBLE_REL_CONTEXT = prove
 (`!S cval env phi ctx base blocks current rows params dt target b G sigma tau.
   GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAncestor rows b)base))phi
    (source_posReadback S cval env phi ctx(source_posAncestor rows b)dt target) /\
   source_posAdmissibleRel S cval env phi ctx base blocks current rows params dt target b G sigma tau ==>
   GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAncestor rows b)base))phi sigma /\
   GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAncestor rows b)base))phi tau`,
  REWRITE_TAC[SOURCE_POS_ADMISSIBLE_REL;SOURCE_POS_ADMISSIBLE_VALUES] THEN MESON_TAC[]);;
let source_positivity_admissible_relation_theorems=[
 "SOURCE_POS_ADMISSIBLE_REL_TRUE",SOURCE_POS_ADMISSIBLE_REL_TRUE;
 "SOURCE_POS_ADMISSIBLE_REL_POINT_FREE",SOURCE_POS_ADMISSIBLE_REL_POINT_FREE;
 "SOURCE_POS_ADMISSIBLE_REL_FRAME",SOURCE_POS_ADMISSIBLE_REL_FRAME;
 "SOURCE_POS_ADMISSIBLE_REL_CONTEXT",SOURCE_POS_ADMISSIBLE_REL_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY ADMISSIBLE RELATION VERIFIED] %s\n%!" name)source_positivity_admissible_relation_theorems;;
