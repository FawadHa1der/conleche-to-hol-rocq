(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_positivity_expansion_selected_true_contexts;;
open Source_anyfuel_prefix;;
open Source_positivity_bound_certificate;;
open Source_positivity_certified_forest;;
open Source_positivity_container_positive;;
open Source_positivity_expansion_scope;;
open Source_positivity_expansion_selected_datum;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_owner_domain;;
open Source_positivity_selected_datum;;
open Source_stored_ctor_results;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_syntax_state;;
open Source_stored_lfp_state;;
open Source_stored_prior_records;;

let SOURCE_ANYFUEL_POS_EXPANSION_INDEXED_CONTEXT = prove
 (`!S env cval phi mode anyFuel blocks current ctx tbl base roots dt target rows b t D.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!k. source_callsSound S cval env phi(source_pureKnot mode k)) /\
   source_lfpFormerRecords S env cval(APPEND blocks[current]) /\
   source_lfpStoredRecords S env cval blocks /\ source_posExpansionScope env blocks(source_ctxNames ctx) /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\ ALL(source_posPositiveContainerKey ctx)(source_posForest roots) /\
   source_lfpConstructorCoverage S env blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage env cval blocks /\ source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_ctxFind ctx=Env_find env /\ source_lfpNames current=source_ctxNames ctx /\ LENGTH base=source_hiAt ctx 0 /\
   source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx tbl base roots /\
   ALL(source_posLeafKey ctx)(source_posForest roots) /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   GSat S cval env(source_variableContext base)phi(source_posReadback S cval env phi ctx[]dt target) /\
   rows=source_posAnnotateForest roots 1 0 /\ 1<=b /\ b<1+LENGTH(source_posForest roots) /\
   t=source_posIndexedNode rows b /\ D=source_posDatum blocks current rows b ==>
   source_posNodeFrame(source_pureKnot mode anyFuel)env ctx t /\
    MEM D blocks /\ source_lfpFormerRecord S D env cval /\
    (!name. MEM name(MAP FST(source_posGroup t)) <=> MEM name(source_lfpNames D)) /\
    source_nestStackClosed(source_posAnc t) /\
    GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAnc t)base))phi
     (source_posReadback S cval env phi ctx(source_posAnc t)dt target) /\
    source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
     (source_hiAt ctx(LENGTH(source_posAnc t)))(source_posStackVariables ctx(source_posAnc t)base)
     (source_posReadback S cval env phi ctx(source_posAnc t)dt target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM t(source_posForest roots)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`roots:source_pos_tree list`;`b:num`]SOURCE_POS_INDEXED_NODE_MEMBER) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[GSYM(ASSUME `rows=source_posAnnotateForest roots 1 0`);
      GSYM(ASSUME `t=source_posIndexedNode rows b`)] THEN DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `~(b=0)` ASSUME_TAC THENL [ASM_MESON_TAC[LE_1];ALL_TAC] THEN
  SUBGOAL_THEN `D=source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ASSUME `D=source_posDatum blocks current rows b`;SOURCE_POS_DATUM];ALL_TAC] THEN
  CONJ_TAC THENL
   [(let cert=REWRITE_RULE[SOURCE_POS_BOUND_CERTIFIED_FOREST;SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST]
     (ASSUME `source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx tbl base roots`) in
    let all=List.find(fun th->is_comb(concl th) &&
     try fst(dest_const(fst(strip_comb(concl th))))="ALL" &&
      aconv(rand(rator(concl th)))`source_posNodeFrame(source_pureKnot mode anyFuel)env ctx` with Failure _->false)(CONJUNCTS cert) in
    MATCH_MP_TAC(SPEC `t:source_pos_tree`(REWRITE_RULE[GSYM ALL_MEM]all)) THEN FIRST_ASSUM ACCEPT_TAC);
    MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`mode:source_mode`;`anyFuel:num`;
     `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
     `base:kexpr list`;`roots:source_pos_tree list`;`dt:num`;`target:num->V`]SOURCE_ANYFUEL_POS_EXPANSION_SELECTED_TRUE_CONTEXTS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISCH_THEN(MP_TAC o SPEC `t:source_pos_tree`) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[LET_DEF;LET_END_DEF;GSYM(ASSUME
       `D=source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t))`)] THEN DISCH_THEN ACCEPT_TAC]]]);;
let source_anyfuel_positivity_expansion_indexed_context_theorems=[
 "SOURCE_ANYFUEL_POS_EXPANSION_INDEXED_CONTEXT",SOURCE_ANYFUEL_POS_EXPANSION_INDEXED_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_positivity_expansion_indexed_context_theorems;;
