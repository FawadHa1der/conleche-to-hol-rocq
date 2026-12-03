(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_positivity_expansion_prior_contexts;;
open Source_anyfuel_prefix;;
open Source_nested_image_closure;;
open Source_parameter_key_context;;
open Source_positivity_bound_certificate;;
open Source_positivity_certified_forest;;
open Source_positivity_container_positive;;
open Source_positivity_expansion_scope;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_node_frames;;
open Source_positivity_readback_context;;
open Source_positivity_stack_induction;;
open Source_positivity_stack_variables;;
open Source_positivity_tree;;
open Source_stored_ctor_results;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_syntax_state;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_names;;
open Source_stored_lfp_state;;
open Source_stored_prior_records;;
open Source_syntax;;

let SOURCE_ANYFUEL_POS_EXPANSION_TRUE_CONTEXTS = prove
 (`!S env cval phi mode anyFuel blocks current ctx tbl base roots dt target.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!k. source_callsSound S cval env phi(source_pureKnot mode k)) /\
   source_lfpFormerRecords S env cval(APPEND blocks[current]) /\
   source_lfpStoredRecords S env cval blocks /\ source_posExpansionScope env blocks(source_ctxNames ctx) /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\ ALL(source_posPositiveContainerKey ctx)(source_posForest roots) /\
   source_lfpConstructorCoverage S env blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage env cval blocks /\ source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_ctxFind ctx=Env_find env /\ source_lfpNames current=source_ctxNames ctx /\ LENGTH base=source_hiAt ctx 0 /\
   source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx tbl base roots /\
   ALL(source_posLeafKey ctx)(source_posForest roots) /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   GSat S cval env(source_variableContext base)phi(source_posReadback S cval env phi ctx[]dt target) ==>
   !t. MEM t(source_posForest roots) ==>
    source_nestStackClosed(source_posAnc t) /\
    GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAnc t)base))phi
     (source_posReadback S cval env phi ctx(source_posAnc t)dt target) /\
    (?D. MEM D blocks /\ source_lfpFormerRecord S D env cval /\
     (!name. MEM name(MAP FST(source_posGroup t)) <=> MEM name(source_lfpNames D)) /\
     source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
      (source_hiAt ctx(LENGTH(source_posAnc t)))(source_posStackVariables ctx(source_posAnc t)base)
      (source_posReadback S cval env phi ctx(source_posAnc t)dt target))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`mode:source_mode`;`anyFuel:num`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `base:kexpr list`;`roots:source_pos_tree list`]SOURCE_ANYFUEL_POS_EXPANSION_PRIOR_CONTEXTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "contexts") THEN
  SUBGOAL_THEN `ALL(\t. source_posOcc t=[])roots /\
    ALL(source_posNodeFrame(source_pureKnot mode anyFuel)env ctx)(source_posForest roots) /\
    ALL(source_posInstNode ctx)(source_posForest roots)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx tbl base roots` THEN
    REWRITE_TAC[SOURCE_POS_BOUND_CERTIFIED_FOREST;SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\t. source_nestStackClosed(source_posAnc t) /\
    GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAnc t)base))phi
     (source_posReadback S cval env phi ctx(source_posAnc t)dt target))(source_posForest roots)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`env:kenv`;`ctx:source_nest_ctx`;`roots:source_pos_tree list`;
     `\prog:source_nest_hole list. source_nestStackClosed prog /\
       GSat S cval env(source_variableContext(source_posStackVariables ctx prog base))phi
        (source_posReadback S cval env phi ctx prog dt target)`]SOURCE_POS_ROOT_STACK_INDUCTION) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[SOURCE_NEST_STACK_CLOSED;ALL;SOURCE_POS_STACK_VARIABLES_NIL] THEN
      X_GEN_TAC `t:source_pos_tree` THEN STRIP_TAC THEN
      USE_THEN "contexts"(fun th -> X_CHOOSE_THEN `D:source_lfp_datum` STRIP_ASSUME_TAC
       (MATCH_MP(SPEC `t:source_pos_tree` th)(ASSUME `MEM t(source_posForest roots)`))) THEN
      SUBGOAL_THEN `source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
       (source_hiAt ctx(LENGTH(source_posAnc t)))(source_posStackVariables ctx(source_posAnc t)base)
       (source_posReadback S cval env phi ctx(source_posAnc t)dt target)` ASSUME_TAC THENL
       [ASM_MESON_TAC[];ALL_TAC] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM SOURCE_NEST_STACK_CLOSED;SOURCE_POS_GROUP_STACK] THEN
        MATCH_MP_TAC SOURCE_NEST_FRAME_STACK_CLOSED THEN
        ASM_MESON_TAC[SOURCE_NEST_STACK_CLOSED;SOURCE_LFP_KEY_CONTEXT_AT;SOURCE_FRAME;ALL_MEM];
        MATCH_MP_TAC SOURCE_POS_NODE_READBACK_CONTEXT THEN MAP_EVERY EXISTS_TAC
         [`D:source_lfp_datum`;`source_pureKnot mode anyFuel`] THEN
        ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_LFP_CONSTRUCTOR_COVERAGE;SOURCE_LFP_NAME_COVERAGE;
         SOURCE_LFP_CTOR_SYNTAX_COVERAGE;SOURCE_LFP_CTOR_RESULT_COVERAGE;SOURCE_NEST_STACK_CLOSED]];
      REWRITE_TAC[]];ALL_TAC] THEN
  X_GEN_TAC `t:source_pos_tree` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_nestStackClosed(source_posAnc t) /\
    GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAnc t)base))phi
     (source_posReadback S cval env phi ctx(source_posAnc t)dt target)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "contexts"(fun th -> X_CHOOSE_THEN `D:source_lfp_datum` STRIP_ASSUME_TAC
   (MATCH_MP(SPEC `t:source_pos_tree` th)(ASSUME `MEM t(source_posForest roots)`))) THEN
  EXISTS_TAC `D:source_lfp_datum` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_anyfuel_positivity_expansion_true_contexts_theorems=[
 "SOURCE_ANYFUEL_POS_EXPANSION_TRUE_CONTEXTS",SOURCE_ANYFUEL_POS_EXPANSION_TRUE_CONTEXTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_positivity_expansion_true_contexts_theorems;;
