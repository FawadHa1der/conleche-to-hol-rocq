(* Concrete selected nodes preserve all stored constructor fits under a
   checked directed ancestor relation. Record and frame witnesses are
   recovered from the existing accepted finite-forest certificate. *)
open Con_leche;;
open Source_positivity_instantiated_frame_fit;;
open Source_positivity_reconstructed_instantiation;;
open Source_positivity_node_stage_metadata;;
open Source_positivity_selected_forest_contexts;;
open Source_positivity_node_parameter_count;;
open Source_positivity_bound_certificate;;
open Source_positivity_binding_goal;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_certified_forest;;
open Source_positivity_node_frames;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_leaf_keys;;
open Source_positivity_stack_variables;;
open Source_stored_prior_records;;
open Source_stored_lfp_state;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_shape;;
open Source_stored_lfp_names;;
open Source_stored_ctor_syntax_state;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_results;;
open Source_parameter_key_context;;
let SOURCE_POS_SELECTED_NODE_FIT_MONO = prove
 (`!S env cval phi mode blocks current ctx tbl base roots t rel.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!k. source_callsSound S cval env phi(source_pureKnot mode k)) /\
   source_lfpFormerState S env cval(APPEND blocks[current]) /\
   source_lfpConstructorCoverage S env blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage env cval blocks /\ source_lfpCtorSyntaxCoverage env blocks /\
   source_lfpCtorReturnGuardCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_ctxFind ctx=Env_find env /\ source_lfpNames current=source_ctxNames ctx /\ LENGTH base=source_hiAt ctx 0 /\
   source_posBoundCertifiedForest(source_core mode)env ctx tbl base roots /\
   ALL(source_posLeafKey ctx)(source_posForest roots) /\ MEM t(source_posForest roots) /\
   source_posMonoContext S ctx(source_posAnc t)(source_hiAt ctx(LENGTH(source_posAnc t)))rel /\
   (!rho rho'. rel rho rho' ==>
    GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAnc t)base))phi rho /\
    GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAnc t)base))phi rho') ==>
   let D=source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t)) in
   (!rho rho'. rel rho rho' ==> !m. m<source_lfpWidth D ==>
    source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))
     (source_groupKeyFrame S cval env phi (source_hiAt ctx(LENGTH(source_posAnc t))) (source_keyArgs(source_posKey t)) rho)(source_groupKeyFrame S cval env phi (source_hiAt ctx(LENGTH(source_posAnc t))) (source_keyArgs(source_posKey t)) rho')
     (source_lfpIndices D m)) /\
   (!rho rho' X Y m idx j xs. rel rho rho' /\ m<source_lfpWidth D /\
    c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t))))(source_lfpWidth D)
     (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))(source_groupKeyFrame S cval env phi (source_hiAt ctx(LENGTH(source_posAnc t))) (source_keyArgs(source_posKey t)) rho))X /\
    c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t))))(source_lfpWidth D)
     (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))(source_groupKeyFrame S cval env phi (source_hiAt ctx(LENGTH(source_posAnc t))) (source_keyArgs(source_posKey t)) rho'))Y /\
    c_tupleLe(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))(source_groupKeyFrame S cval env phi (source_hiAt ctx(LENGTH(source_posAnc t))) (source_keyArgs(source_posKey t)) rho))X Y /\
    source_lfpFit S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))(source_groupKeyFrame S cval env phi (source_hiAt ctx(LENGTH(source_posAnc t))) (source_keyArgs(source_posKey t)) rho)X m idx j xs ==>
    source_lfpFit S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)))(source_groupKeyFrame S cval env phi (source_hiAt ctx(LENGTH(source_posAnc t))) (source_keyArgs(source_posKey t)) rho')Y m idx j xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `D=source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t))` THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`mode:source_mode`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `base:kexpr list`;`roots:source_pos_tree list`]SOURCE_POS_SELECTED_FOREST_CONTEXTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `t:source_pos_tree`) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  REWRITE_TAC[GSYM(ASSUME `D=source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t))`)] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `source_posNodeFrame(source_core mode)env ctx t /\ source_posInstNode ctx t /\
   source_posContainerKey ctx t /\ source_posNodeBindings ctx base t` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_posBoundCertifiedForest(source_core mode)env ctx tbl base roots` THEN
    REWRITE_TAC[SOURCE_POS_BOUND_CERTIFIED_FOREST;SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST] THEN
    STRIP_TAC THEN ASM_MESON_TAC[ALL_MEM;SOURCE_POS_LEAF_KEY];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpStoredRecords S env cval blocks /\ source_posFormerScope env blocks(source_ctxNames ctx)`
   STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SOURCE_LFP_STORED_RECORDS] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SOURCE_LFP_FORMER_RECORDS] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_STATE;SOURCE_LFP_FORMER_RECORDS;MEM_APPEND];
      MATCH_MP_TAC SOURCE_POS_STORED_FORMER_SCOPE THEN MAP_EVERY EXISTS_TAC
       [`S:st_ops`;`cval:kname->(kname->num)->V`;`current:source_lfp_datum`] THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\
   source_lfpCtorReturnGuards D env /\ source_lfpCtorResults D env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_SHAPE_COVERAGE;SOURCE_LFP_CONSTRUCTOR_COVERAGE;SOURCE_LFP_CTOR_SYNTAX_COVERAGE;
     SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE;SOURCE_LFP_CTOR_RESULT_COVERAGE;SOURCE_LFP_NAME_COVERAGE];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_keyLevels(source_posKey t))=LENGTH(source_lfpLparams D) /\
   LENGTH(source_keyArgs(source_posKey t))=LENGTH(source_lfpParams D)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_POS_NODE_LEVEL_ARITY THEN MAP_EVERY EXISTS_TAC
       [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`ctx:source_nest_ctx`;`source_core mode`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_POS_NODE_PARAMETER_COUNT THEN MAP_EVERY EXISTS_TAC
       [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`ctx:source_nest_ctx`] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_POS_NODE_FRAME]];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpKeyContext S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
   (source_hiAt ctx(LENGTH(source_posAnc t)))rel` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT] THEN EXISTS_TAC `source_posStackVariables ctx(source_posAnc t)base` THEN
    ASM_SIMP_TAC[SOURCE_POS_STACK_VARIABLES_LENGTH] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_frame(source_hiAt ctx(LENGTH(source_posAnc t))))(source_keyArgs(source_posKey t))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN
    UNDISCH_TAC `source_posNodeBindings ctx base t` THEN REWRITE_TAC[SOURCE_POS_NODE_BINDINGS] THEN
    STRIP_TAC THEN ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;`phi:kname->num`;
   `source_core mode`;`ctx:source_nest_ctx`;`source_posAnc t`;`source_hiAt ctx(LENGTH(source_posAnc t))`;
   `source_keyLevels(source_posKey t)`;`source_keyArgs(source_posKey t)`;`source_posGroup t`;`source_posKids t`;
   `D:source_lfp_datum`;`rel:(num->V)->(num->V)->bool`]SOURCE_POS_INST_FRAME_FIT_MONO) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_REWRITE_TAC[SOURCE_CORE];
    MATCH_MP_TAC SOURCE_POS_CERTIFIED_NODE_INST_FRAME THEN MAP_EVERY EXISTS_TAC
     [`tbl:source_nest_ctor_nf list`;`roots:source_pos_tree list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_POS_BOUND_CERTIFIED_FOREST];
    REFL_TAC]);;
let source_positivity_selected_node_fit_theorems=["SOURCE_POS_SELECTED_NODE_FIT_MONO",SOURCE_POS_SELECTED_NODE_FIT_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY SELECTED NODE FIT VERIFIED] %s\n%!" name)source_positivity_selected_node_fit_theorems;;
