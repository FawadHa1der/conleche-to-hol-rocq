(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_positivity_checked_node_context;;
open Source_anyfuel_prefix;;
open Source_positivity_bound_certificate;;
open Source_positivity_certified_forest;;
open Source_positivity_container_positive;;
open Source_positivity_expansion_selected_datum;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_leaf_keys;;
open Source_stored_ctor_results;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_syntax_state;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_names;;
open Source_stored_lfp_shape;;
open Source_stored_lfp_state;;

let SOURCE_ANYFUEL_POS_EXPANSION_FOREST_CONTEXTS = prove
 (`!S env cval phi mode anyFuel blocks current ctx tbl base roots.
   GradedEnvModel S env cval /\ (!k. source_callsSound S cval env phi(source_pureKnot mode k)) /\
   source_lfpFormerRecords S env cval(APPEND blocks[current]) /\
   source_lfpStoredRecords S env cval blocks /\ source_posExpansionScope env blocks(source_ctxNames ctx) /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\
   source_lfpConstructorCoverage S env blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage env cval blocks /\ source_ctxFind ctx=Env_find env /\
   source_lfpNames current=source_ctxNames ctx /\ LENGTH base=source_hiAt ctx 0 /\
   source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx tbl base roots /\
   ALL(source_posLeafKey ctx)(source_posForest roots) /\
   ALL(source_posPositiveContainerKey ctx)(source_posForest roots) ==>
   !t. MEM t(source_posForest roots) ==>
    let D=source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t)) in
    MEM D blocks /\ source_lfpFormerRecord S D env cval /\
     (!name. MEM name(MAP FST(source_posGroup t)) <=> MEM name(source_lfpNames D)) /\
     (!rho. GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAnc t)base))phi rho ==>
      source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
       (source_hiAt ctx(LENGTH(source_posAnc t)))(source_posStackVariables ctx(source_posAnc t)base)rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `t:source_pos_tree` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  SUBGOAL_THEN `source_posNodeFrame(source_pureKnot mode anyFuel)env ctx t /\ source_posInstNode ctx t /\
    source_posNodeBindings ctx base t /\ source_posOutsideKey ctx t /\ source_posContainerKey ctx t /\ source_posPositiveContainerKey ctx t`
   STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx tbl base roots` THEN
    REWRITE_TAC[SOURCE_POS_BOUND_CERTIFIED_FOREST;SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST] THEN
    STRIP_TAC THEN ASM_MESON_TAC[ALL_MEM;SOURCE_POS_LEAF_KEY];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `current:source_lfp_datum`;`source_pureKnot mode anyFuel`;`ctx:source_nest_ctx`;`t:source_pos_tree`]SOURCE_POS_EXPANSION_NODE_SELECTED_DATUM) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `rho:num->V` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_ANYFUEL_POS_NODE_CHECKED_CONTEXT THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_LFP_CONSTRUCTOR_COVERAGE;SOURCE_LFP_SHAPE_COVERAGE;SOURCE_LFP_NAME_COVERAGE]);;
let source_anyfuel_positivity_expansion_forest_contexts_theorems=[
 "SOURCE_ANYFUEL_POS_EXPANSION_FOREST_CONTEXTS",SOURCE_ANYFUEL_POS_EXPANSION_FOREST_CONTEXTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_positivity_expansion_forest_contexts_theorems;;
