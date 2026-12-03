(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_positivity_expansion_forest_contexts;;
open Source_anyfuel_positivity_expansion_true_contexts;;
open Source_anyfuel_prefix;;
open Source_positivity_container_positive;;
open Source_positivity_expansion_scope;;
open Source_stored_ctor_return_guards;;
open Source_stored_lfp_state;;
open Source_stored_prior_records;;

let SOURCE_ANYFUEL_POS_EXPANSION_SELECTED_TRUE_CONTEXTS = prove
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
    let D=source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t)) in
    MEM D blocks /\ source_lfpFormerRecord S D env cval /\
    (!name. MEM name(MAP FST(source_posGroup t)) <=> MEM name(source_lfpNames D)) /\
    source_nestStackClosed(source_posAnc t) /\
    GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAnc t)base))phi
     (source_posReadback S cval env phi ctx(source_posAnc t)dt target) /\
    source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
     (source_hiAt ctx(LENGTH(source_posAnc t)))(source_posStackVariables ctx(source_posAnc t)base)
     (source_posReadback S cval env phi ctx(source_posAnc t)dt target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`mode:source_mode`;`anyFuel:num`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `base:kexpr list`;`roots:source_pos_tree list`;`dt:num`;`target:num->V`]SOURCE_ANYFUEL_POS_EXPANSION_TRUE_CONTEXTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "true_contexts") THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`mode:source_mode`;`anyFuel:num`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `base:kexpr list`;`roots:source_pos_tree list`]SOURCE_ANYFUEL_POS_EXPANSION_FOREST_CONTEXTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "selected_contexts") THEN
  X_GEN_TAC `t:source_pos_tree` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  REMOVE_THEN "true_contexts"(MP_TAC o SPEC `t:source_pos_tree`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "selected_contexts"(MP_TAC o SPEC `t:source_pos_tree`) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
let source_anyfuel_positivity_expansion_selected_true_contexts_theorems=[
 "SOURCE_ANYFUEL_POS_EXPANSION_SELECTED_TRUE_CONTEXTS",SOURCE_ANYFUEL_POS_EXPANSION_SELECTED_TRUE_CONTEXTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_positivity_expansion_selected_true_contexts_theorems;;
