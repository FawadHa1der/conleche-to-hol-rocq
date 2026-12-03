(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_positivity_expansion_selected_true_contexts;;
open Source_anyfuel_prefix;;
open Source_block_telescope;;
open Source_positivity_admissible_values;;
open Source_positivity_bound_certificate;;
open Source_positivity_certified_forest;;
open Source_positivity_container_positive;;
open Source_positivity_expansion_scope;;
open Source_positivity_hole_members;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_owner_carrier;;
open Source_positivity_owner_domain;;
open Source_positivity_owner_frame;;
open Source_positivity_selected_datum;;
open Source_stored_ctor_results;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_syntax_state;;
open Source_stored_lfp_domain_state;;
open Source_stored_prior_records;;

let SOURCE_ANYFUEL_POS_EXPANSION_INHERITED_CARRIER = prove
 (`!S env cval phi mode anyFuel blocks current ctx tbl base roots rows params dt target b i h.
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
   GSat S cval env(source_variableContext base)phi(source_posReadback S cval env phi ctx[]dt target) /\
   rows=source_posAnnotateForest roots 1 0 /\ 1<=b /\ b<1+LENGTH(source_posForest roots) /\
   source_nthOption(REVERSE(source_posAnc(source_posIndexedNode rows b)))i=SOME h ==>
   source_posOwnerOrigin roots ctx rows b i(source_posOwner rows b i) /\
   source_lfpMember(source_posDatum blocks current rows(source_posOwner rows b i))(source_keyName(source_holeKey h))<
    source_lfpWidth(source_posDatum blocks current rows(source_posOwner rows b i)) /\
   source_posReadback S cval env phi ctx(source_posAnc(source_posIndexedNode rows b))dt target
    (source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows b)))-1-(source_hiAt ctx 0+i))=
   source_lfpHole S(source_posDatum blocks current rows(source_posOwner rows b i))
    (source_posLevels blocks current rows phi(source_posOwner rows b i))
    (source_posTrueFrame S cval env phi ctx rows params dt target(source_posOwner rows b i))
    (source_lfpCarrier S(source_posDatum blocks current rows(source_posOwner rows b i))
     (source_posLevels blocks current rows phi(source_posOwner rows b i))
     (source_posTrueFrame S cval env phi ctx rows params dt target(source_posOwner rows b i)))
    (source_lfpMember(source_posDatum blocks current rows(source_posOwner rows b i))(source_keyName(source_holeKey h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\t. source_posOcc t=[])roots /\
   ALL(source_posNodeFrame(source_pureKnot mode anyFuel)env ctx)(source_posForest roots)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx tbl base roots` THEN
    REWRITE_TAC[SOURCE_POS_BOUND_CERTIFIED_FOREST;SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_posOwnerOrigin roots ctx rows b i(source_posOwner rows b i)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_OWNER_FRAME THEN MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`env:kenv`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;LENGTH_REVERSE];ALL_TAC] THEN
  SUBGOAL_THEN `~(source_posOwner rows b i=0) /\
   MEM(source_posIndexedNode rows(source_posOwner rows b i))(source_posForest roots)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_POS_OWNER_ORIGIN;LE_1];
     ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_POS_INDEXED_NODE_MEMBER THEN ASM_MESON_TAC[SOURCE_POS_OWNER_ORIGIN]];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`mode:source_mode`;`anyFuel:num`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `base:kexpr list`;`roots:source_pos_tree list`;`dt:num`;`target:num->V`]SOURCE_ANYFUEL_POS_EXPANSION_SELECTED_TRUE_CONTEXTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `source_posIndexedNode rows(source_posOwner rows b i)`) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `rows=source_posAnnotateForest roots 1 0`]) THEN
  ASSUME_TAC(ASSUME `rows=source_posAnnotateForest roots 1 0`) THEN
  ASM_REWRITE_TAC[SOURCE_POS_DATUM;SOURCE_POS_LEVELS;SOURCE_POS_TRUE_FRAME;SOURCE_POS_ANCESTOR] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_OWNER_MEMBER THEN MAP_EVERY EXISTS_TAC
     [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`roots:source_pos_tree list`;`ctx:source_nest_ctx`;
      `source_posAnnotateForest roots 1 0`;`b:num`;`i:num`;`source_posOwner rows b i`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_POS_OWNER_CARRIER THEN MAP_EVERY EXISTS_TAC
   [`roots:source_pos_tree list`;`source_pureKnot mode anyFuel`;
    `source_posStackVariables ctx(source_posAnc(source_posIndexedNode rows(source_posOwner rows b i)))base`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_LFP_CONSTRUCTOR_COVERAGE;
    SOURCE_LFP_CTOR_SYNTAX_COVERAGE;SOURCE_LFP_CTOR_RESULT_COVERAGE]);;
let source_anyfuel_positivity_expansion_inherited_carrier_theorems=[
 "SOURCE_ANYFUEL_POS_EXPANSION_INHERITED_CARRIER",SOURCE_ANYFUEL_POS_EXPANSION_INHERITED_CARRIER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_positivity_expansion_inherited_carrier_theorems;;
