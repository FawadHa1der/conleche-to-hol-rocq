(* The actual forest's owner and typed readback facts construct the
   directed positivity context from admissible values to the true frame. *)
open Con_leche;;

open Source_positivity_expansion_scope;;
open Source_positivity_container_positive;;
open Source_stored_prior_records;;
open Source_stored_ctor_syntax_state;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_results;;
open Source_positivity_ambient_forward_relation;;
open Source_positivity_monotone_context;;
open Source_positivity_ambient_hole_model;;
open Source_positivity_expansion_selected_true_contexts;;
open Source_positivity_admissible_values;;
open Source_positivity_ambient_values;;
open Source_positivity_owner_domain;;
let SOURCE_POS_AMBIENT_FORWARD_MONO_CONTEXT = prove
 (`!S cval env phi rootPhi ctx base blocks current roots rows params dt target b G.
   SetTheory S /\ source_posAmbientHoleModel S cval env phi rootPhi ctx blocks current roots rows params dt target b /\
   (!owner m idx z. G owner m idx z ==>
    st_mem S z(st_app S(source_lfpCarrier S(source_posDatum blocks current rows owner)(source_posAmbientLevels blocks current rows phi rootPhi owner)
     (source_posTrueFrame S cval env phi ctx rows params dt target owner)m)idx)) ==>
   source_posMonoContext S ctx(source_posAncestor rows b)(source_hiAt ctx(LENGTH(source_posAncestor rows b)))
    (source_posAmbientForwardRel S cval env phi rootPhi ctx base blocks current rows params dt target b G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_MONO_CONTEXT;LE_REFL;SOURCE_POS_AMBIENT_FORWARD_AGREES] THEN
  MATCH_MP_TAC SOURCE_POS_AMBIENT_FORWARD_OCC_MONO THEN EXISTS_TAC `roots:source_pos_tree list` THEN ASM_REWRITE_TAC[]);;
let SOURCE_POS_AMBIENT_FOREST_FORWARD_CONTEXT = prove
 (`!S env cval phi rootPhi mode blocks current ctx tbl base roots rows params dt target b G.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!k. source_callsSound S cval env phi(source_pureKnot mode k)) /\
   source_lfpFormerRecords S env cval(APPEND blocks[current]) /\
   source_lfpStoredRecords S env cval blocks /\ source_posExpansionScope env blocks(source_ctxNames ctx) /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\ ALL(source_posPositiveContainerKey ctx)(source_posForest roots) /\ source_lfpTableShape current /\
   source_lfpConstructorCoverage S env blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage env cval blocks /\ source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_ctxFind ctx=Env_find env /\ source_lfpNames current=source_ctxNames ctx /\ LENGTH base=source_hiAt ctx 0 /\
   LENGTH(source_ctxParams ctx)=LENGTH(source_lfpParams current) /\ source_lfpLevel current rootPhi=Level_eval phi(source_ctxSort ctx) /\
   source_posBoundCertifiedForest(source_core mode)env ctx tbl base roots /\
   ALL(source_posLeafKey ctx)(source_posForest roots) /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   GSat S cval env(source_variableContext base)phi(source_posReadback S cval env phi ctx[]dt target) /\
   source_posReadback S cval env phi ctx[]dt target=source_lfpFrame S current rootPhi params(source_lfpCarrier S current rootPhi params) /\
   rows=source_posAnnotateForest roots 1 0 /\ 1<=b /\ b<1+LENGTH(source_posForest roots) /\
   (!owner m idx z. G owner m idx z ==>
    st_mem S z(st_app S(source_lfpCarrier S(source_posDatum blocks current rows owner)(source_posAmbientLevels blocks current rows phi rootPhi owner)
     (source_posTrueFrame S cval env phi ctx rows params dt target owner)m)idx)) ==>
   source_posMonoContext S ctx(source_posAncestor rows b)(source_hiAt ctx(LENGTH(source_posAncestor rows b)))
    (source_posAmbientForwardRel S cval env phi rootPhi ctx base blocks current rows params dt target b G) /\
   (!sigma tau. source_posAmbientForwardRel S cval env phi rootPhi ctx base blocks current rows params dt target b G sigma tau ==>
    GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAncestor rows b)base))phi sigma /\
    GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAncestor rows b)base))phi tau)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_posAmbientHoleModel S cval env phi rootPhi ctx blocks current roots rows params dt target b` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_AMBIENT_FOREST_HOLE_MODEL THEN MAP_EVERY EXISTS_TAC
     [`mode:source_mode`;`tbl:source_nest_ctor_nf list`;`base:kexpr list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_AMBIENT_FORWARD_MONO_CONTEXT THEN EXISTS_TAC `roots:source_pos_tree list` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `~(b=0) /\ MEM(source_posIndexedNode rows b)(source_posForest roots)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[LE_1];ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_POS_INDEXED_NODE_MEMBER THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`mode:source_mode`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `base:kexpr list`;`roots:source_pos_tree list`;`dt:num`;`target:num->V`]SOURCE_POS_EXPANSION_SELECTED_TRUE_CONTEXTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `source_posIndexedNode rows b`) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`tau:num->V`] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_POS_AMBIENT_FORWARD_CONTEXT THEN MAP_EVERY EXISTS_TAC
   [`rootPhi:kname->num`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;`params:num->V`;`dt:num`;`target:num->V`;
    `G:num->num->V->V->bool`] THEN ASM_REWRITE_TAC[SOURCE_POS_ANCESTOR]);;
let source_positivity_ambient_forest_forward_context_theorems=[
 "SOURCE_POS_AMBIENT_FORWARD_MONO_CONTEXT",SOURCE_POS_AMBIENT_FORWARD_MONO_CONTEXT;
 "SOURCE_POS_AMBIENT_FOREST_FORWARD_CONTEXT",SOURCE_POS_AMBIENT_FOREST_FORWARD_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT FOREST FORWARD CONTEXT VERIFIED] %s\n%!" name)source_positivity_ambient_forest_forward_context_theorems;;
