(* The actual forest's owner and typed readback facts construct the
   directed positivity context from admissible values to the true frame. *)
open Con_leche;;
open Source_positivity_forward_relation;;
open Source_positivity_monotone_context;;
open Source_positivity_hole_model;;
open Source_positivity_selected_true_contexts;;
open Source_positivity_admissible_values;;
open Source_positivity_owner_domain;;
let SOURCE_POS_FORWARD_MONO_CONTEXT = prove
 (`!S cval env phi ctx base blocks current roots rows params dt target b G.
   SetTheory S /\ source_posHoleModel S cval env phi ctx blocks current roots rows params dt target b /\
   (!owner m idx z. G owner m idx z ==>
    st_mem S z(st_app S(source_lfpCarrier S(source_posDatum blocks current rows owner)(source_posLevels blocks current rows phi owner)
     (source_posTrueFrame S cval env phi ctx rows params dt target owner)m)idx)) ==>
   source_posMonoContext S ctx(source_posAncestor rows b)(source_hiAt ctx(LENGTH(source_posAncestor rows b)))
    (source_posForwardRel S cval env phi ctx base blocks current rows params dt target b G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_MONO_CONTEXT;LE_REFL;SOURCE_POS_FORWARD_AGREES] THEN
  MATCH_MP_TAC SOURCE_POS_FORWARD_OCC_MONO THEN EXISTS_TAC `roots:source_pos_tree list` THEN ASM_REWRITE_TAC[]);;
let SOURCE_POS_FOREST_FORWARD_CONTEXT = prove
 (`!S env cval phi mode blocks current ctx tbl base roots rows params dt target b G.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!k. source_callsSound S cval env phi(source_pureKnot mode k)) /\
   source_lfpFormerState S env cval(APPEND blocks[current]) /\ source_lfpTableShape current /\
   source_lfpConstructorCoverage S env blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage env cval blocks /\ source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_ctxFind ctx=Env_find env /\ source_lfpNames current=source_ctxNames ctx /\ LENGTH base=source_hiAt ctx 0 /\
   LENGTH(source_ctxParams ctx)=LENGTH(source_lfpParams current) /\ source_lfpLevel current phi=Level_eval phi(source_ctxSort ctx) /\
   source_posBoundCertifiedForest(source_core mode)env ctx tbl base roots /\
   ALL(source_posLeafKey ctx)(source_posForest roots) /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   GSat S cval env(source_variableContext base)phi(source_posReadback S cval env phi ctx[]dt target) /\
   source_posReadback S cval env phi ctx[]dt target=source_lfpFrame S current phi params(source_lfpCarrier S current phi params) /\
   rows=source_posAnnotateForest roots 1 0 /\ 1<=b /\ b<1+LENGTH(source_posForest roots) /\
   (!owner m idx z. G owner m idx z ==>
    st_mem S z(st_app S(source_lfpCarrier S(source_posDatum blocks current rows owner)(source_posLevels blocks current rows phi owner)
     (source_posTrueFrame S cval env phi ctx rows params dt target owner)m)idx)) ==>
   source_posMonoContext S ctx(source_posAncestor rows b)(source_hiAt ctx(LENGTH(source_posAncestor rows b)))
    (source_posForwardRel S cval env phi ctx base blocks current rows params dt target b G) /\
   (!sigma tau. source_posForwardRel S cval env phi ctx base blocks current rows params dt target b G sigma tau ==>
    GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAncestor rows b)base))phi sigma /\
    GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAncestor rows b)base))phi tau)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_posHoleModel S cval env phi ctx blocks current roots rows params dt target b` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_FOREST_HOLE_MODEL THEN MAP_EVERY EXISTS_TAC
     [`mode:source_mode`;`tbl:source_nest_ctor_nf list`;`base:kexpr list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_FORWARD_MONO_CONTEXT THEN EXISTS_TAC `roots:source_pos_tree list` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `~(b=0) /\ MEM(source_posIndexedNode rows b)(source_posForest roots)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[LE_1];ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_POS_INDEXED_NODE_MEMBER THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`mode:source_mode`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `base:kexpr list`;`roots:source_pos_tree list`;`dt:num`;`target:num->V`]SOURCE_POS_SELECTED_TRUE_CONTEXTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `source_posIndexedNode rows b`) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`tau:num->V`] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_POS_FORWARD_CONTEXT THEN MAP_EVERY EXISTS_TAC
   [`blocks:source_lfp_datum list`;`current:source_lfp_datum`;`params:num->V`;`dt:num`;`target:num->V`;
    `G:num->num->V->V->bool`] THEN ASM_REWRITE_TAC[SOURCE_POS_ANCESTOR]);;
let source_positivity_forest_forward_context_theorems=[
 "SOURCE_POS_FORWARD_MONO_CONTEXT",SOURCE_POS_FORWARD_MONO_CONTEXT;
 "SOURCE_POS_FOREST_FORWARD_CONTEXT",SOURCE_POS_FOREST_FORWARD_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY FOREST FORWARD CONTEXT VERIFIED] %s\n%!" name)source_positivity_forest_forward_context_theorems;;
