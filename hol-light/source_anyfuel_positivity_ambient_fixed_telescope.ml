(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_positivity_expansion_forest_contexts;;
open Source_anyfuel_prefix;;
open Source_lfp_pinned_clause;;
open Source_positivity_admissible_values;;
open Source_positivity_ambient_values;;
open Source_positivity_bound_certificate;;
open Source_positivity_certified_forest;;
open Source_positivity_container_positive;;
open Source_positivity_expansion_scope;;
open Source_positivity_expansion_selected_datum;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_leaf_keys;;
open Source_positivity_node_frames;;
open Source_positivity_node_index_domains;;
open Source_positivity_node_pinned_ok;;
open Source_positivity_owner_domain;;
open Source_positivity_selected_datum;;
open Source_stored_ctor_results;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_syntax_state;;
open Source_stored_group_index_agreement;;
open Source_stored_index_base;;
open Source_stored_lfp_names;;
open Source_stored_lfp_shape;;
open Source_stored_lfp_state;;
open Source_stored_prior_records;;

let SOURCE_ANYFUEL_POS_AMBIENT_FIXED_TELESCOPE = prove
 (`!S env cval phi rootPhi mode anyFuel blocks current ctx tbl base roots rows params dt target b G rho.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!k. source_callsSound S cval env phi(source_pureKnot mode k)) /\
   source_lfpFormerRecords S env cval(APPEND blocks[current]) /\
   source_lfpStoredRecords S env cval blocks /\ source_posExpansionScope env blocks(source_ctxNames ctx) /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\ ALL(source_posPositiveContainerKey ctx)(source_posForest roots) /\
   source_lfpConstructorCoverage S env blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage env cval blocks /\ source_ctxFind ctx=Env_find env /\
   source_lfpNames current=source_ctxNames ctx /\ LENGTH base=source_hiAt ctx 0 /\
   source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx tbl base roots /\
   ALL(source_posLeafKey ctx)(source_posForest roots) /\
   rows=source_posAnnotateForest roots 1 0 /\ b<1+LENGTH(source_posForest roots) /\
   source_posAmbientNodeAdmissible S cval env phi rootPhi ctx base blocks current rows params dt target b G rho ==>
   !m. m<source_lfpWidth(source_posDatum blocks current rows b) ==>
    source_teleEq S(source_lfpFrozenValues(source_posDatum blocks current rows b))
     (source_lfpFrozenEnv(source_posDatum blocks current rows b))(source_posAmbientLevels blocks current rows phi rootPhi b)rho
     (source_posTrueFrame S cval env phi ctx rows params dt target b)
     (source_lfpIndices(source_posDatum blocks current rows b)m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `b=0` THENL
   [SUBGOAL_THEN `(rho:num->V)=params` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_POS_AMBIENT_NODE_ADMISSIBLE];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_POS_DATUM;SOURCE_POS_AMBIENT_LEVELS;SOURCE_POS_TRUE_FRAME;SOURCE_TELE_EQ_REFL];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(source_posIndexedNode rows b)(source_posForest roots)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_POS_INDEXED_NODE_MEMBER THEN
    ASM_REWRITE_TAC[ONE;LE_SUC_LT;LT_NZ];ALL_TAC] THEN
  SUBGOAL_THEN `source_posNodeFrame(source_pureKnot mode anyFuel)env ctx(source_posIndexedNode rows b) /\
    source_posInstNode ctx(source_posIndexedNode rows b)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx tbl base roots` THEN
    REWRITE_TAC[SOURCE_POS_BOUND_CERTIFIED_FOREST;SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST] THEN
    STRIP_TAC THEN ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`mode:source_mode`;`anyFuel:num`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `base:kexpr list`;`roots:source_pos_tree list`]SOURCE_ANYFUEL_POS_EXPANSION_FOREST_CONTEXTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `source_posIndexedNode rows b`) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_posAmbientNodeAdmissible S cval env phi rootPhi ctx base blocks current rows params dt target b G rho` THEN
  ASM_REWRITE_TAC[SOURCE_POS_AMBIENT_NODE_ADMISSIBLE;SOURCE_POS_ANCESTOR] THEN
  DISCH_THEN(X_CHOOSE_THEN `sigma:num->V` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_lfpKeyContextAt S(source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey(source_posIndexedNode rows b))))
    env cval phi(source_keyLevels(source_posKey(source_posIndexedNode rows b)))(source_keyArgs(source_posKey(source_posIndexedNode rows b)))
    (source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows b))))
    (source_posStackVariables ctx(source_posAnc(source_posIndexedNode rows b))base)sigma /\
   source_agreeOff(source_closedHoles(source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows b))))
    (source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows b)))))sigma
    (source_posReadback S cval env phi ctx(source_posAnc(source_posIndexedNode rows b))dt target)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SOURCE_POS_AMBIENT_ADMISSIBLE_VALUES]) THEN
    ASM_REWRITE_TAC[SOURCE_POS_ANCESTOR] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_POS_AMBIENT_CLAUSE;SOURCE_POS_DATUM;SOURCE_POS_AMBIENT_LEVELS;SOURCE_POS_TRUE_FRAME;SOURCE_POS_ANCESTOR] THEN
  MATCH_MP_TAC SOURCE_POS_NODE_INDEX_DOMAINS THEN
  MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`source_posStackVariables ctx(source_posAnc(source_posIndexedNode rows b))base`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_LFP_SHAPE_COVERAGE;SOURCE_LFP_NAME_COVERAGE]);;
let source_anyfuel_positivity_ambient_fixed_telescope_theorems=[
 "SOURCE_ANYFUEL_POS_AMBIENT_FIXED_TELESCOPE",SOURCE_ANYFUEL_POS_AMBIENT_FIXED_TELESCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_positivity_ambient_fixed_telescope_theorems;;
