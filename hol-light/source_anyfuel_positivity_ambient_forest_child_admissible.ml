(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_positivity_expansion_forest_contexts;;
open Source_anyfuel_positivity_expansion_selected_true_contexts;;
open Source_anyfuel_prefix;;
open Source_positivity_admissible_values;;
open Source_positivity_ambient_child_admissible;;
open Source_positivity_ambient_values;;
open Source_positivity_bound_certificate;;
open Source_positivity_certified_forest;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_owner_domain;;
open Source_positivity_selected_datum;;
open Source_stored_ctor_results;;
open Source_stored_ctor_syntax_state;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_names;;
open Source_stored_lfp_shape;;

let SOURCE_ANYFUEL_POS_AMBIENT_FOREST_CHILD_ADMISSIBLE = prove
 (`!S env cval phi rootPhi mode anyFuel blocks current ctx tbl base roots rows initial dt target b child t D sigma X G.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!k. source_callsSound S cval env phi(source_pureKnot mode k)) /\
   source_lfpFormerRecords S env cval(APPEND blocks[current]) /\
   source_lfpStoredRecords S env cval blocks /\ source_posExpansionScope env blocks(source_ctxNames ctx) /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   ALL(source_posPositiveContainerKey ctx)(source_posForest roots) /\
   source_lfpConstructorCoverage S env blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage env cval blocks /\ source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_ctxFind ctx=Env_find env /\ source_lfpNames current=source_ctxNames ctx /\ LENGTH base=source_hiAt ctx 0 /\
   source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx tbl base roots /\
   ALL(source_posLeafKey ctx)(source_posForest roots) /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   GSat S cval env(source_variableContext base)phi(source_posReadback S cval env phi ctx[]dt target) /\
   rows=source_posAnnotateForest roots 1 0 /\ 1<=b /\ b<1+LENGTH(source_posForest roots) /\
   b<child /\ source_posParent rows child=b /\ t=source_posIndexedNode rows b /\ D=source_posDatum blocks current rows b /\
   source_posAncestor rows child=source_posGroupStack ctx(source_posAnc t)
    (source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t) /\
   source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target b G sigma /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(source_posLevels blocks current rows phi b))(source_lfpWidth D)
    (source_lfpIndexSpace S D(source_posLevels blocks current rows phi b)
     (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))sigma))X ==>
   source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target child
    (c_nestAddOwn(st_core S)G b(source_lfpWidth D)
     (source_lfpIndexSpace S D(source_posLevels blocks current rows phi b)
      (source_posTrueFrame S cval env phi ctx rows initial dt target b))X)
    (source_consValues(source_lfpGroupValues S D(source_posLevels blocks current rows phi b)
      (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))sigma)
      X(source_posGroup t))sigma)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(b=0) /\ MEM t(source_posForest roots)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[LE_1];ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_POS_INDEXED_NODE_MEMBER THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `D=source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_POS_DATUM];ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`mode:source_mode`;`anyFuel:num`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `base:kexpr list`;`roots:source_pos_tree list`;`dt:num`;`target:num->V`]SOURCE_ANYFUEL_POS_EXPANSION_SELECTED_TRUE_CONTEXTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `t:source_pos_tree`) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  REWRITE_TAC[GSYM(ASSUME `D=source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t))`)] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_posNodeFrame(source_pureKnot mode anyFuel)env ctx t /\ source_posInstNode ctx t` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx tbl base roots`) THEN
    REWRITE_TAC[SOURCE_POS_BOUND_CERTIFIED_FOREST;SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST] THEN
    STRIP_TAC THEN ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\
   source_lfpCtorResults D env /\ source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_SHAPE_COVERAGE;SOURCE_LFP_CONSTRUCTOR_COVERAGE;SOURCE_LFP_CTOR_SYNTAX_COVERAGE;
     SOURCE_LFP_CTOR_RESULT_COVERAGE;SOURCE_LFP_NAME_COVERAGE];ALL_TAC] THEN
  SUBGOAL_THEN `GSat S cval env(source_variableContext(source_posStackVariables ctx(source_posAnc t)base))phi sigma` ASSUME_TAC THENL
   [MP_TAC(CONJUNCT1(REWRITE_RULE[SOURCE_POS_AMBIENT_ADMISSIBLE_VALUES]
     (ASSUME `source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target b G sigma`))) THEN
    ASM_REWRITE_TAC[SOURCE_POS_ANCESTOR];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
    (source_hiAt ctx(LENGTH(source_posAnc t)))(source_posStackVariables ctx(source_posAnc t)base)sigma` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`mode:source_mode`;`anyFuel:num`;
     `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
     `base:kexpr list`;`roots:source_pos_tree list`]SOURCE_ANYFUEL_POS_EXPANSION_FOREST_CONTEXTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `t:source_pos_tree`) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
    REWRITE_TAC[GSYM(ASSUME `D=source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey t))`)] THEN
    ASM_MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_POS_AMBIENT_CHILD_GROUP_ADMISSIBLE THEN EXISTS_TAC `source_pureKnot mode anyFuel` THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `rows=source_posAnnotateForest roots 1 0`;
   ASSUME `t=source_posIndexedNode rows b`;ASSUME `D=source_posDatum blocks current rows b`;
   SOURCE_POS_DATUM;ASSUME `~(b=0)`]) THEN
  ASSUME_TAC(ASSUME `~(b=0)`) THEN ASM_REWRITE_TAC[SOURCE_POS_DATUM]);;
let source_anyfuel_positivity_ambient_forest_child_admissible_theorems=[
 "SOURCE_ANYFUEL_POS_AMBIENT_FOREST_CHILD_ADMISSIBLE",SOURCE_ANYFUEL_POS_AMBIENT_FOREST_CHILD_ADMISSIBLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_positivity_ambient_forest_child_admissible_theorems;;
