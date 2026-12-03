(* Actual forest execution constructs the complete semantic description
   of every active hole. It retains owner, arity, universe, and true value. *)
open Con_leche;;

open Source_positivity_hole_model;;
open Source_positivity_expansion_scope;;
open Source_positivity_container_positive;;
open Source_stored_prior_records;;
open Source_stored_ctor_syntax_state;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_results;;
open Source_positivity_admissible_values;;
open Source_positivity_selected_datum;;
open Source_positivity_expansion_selected_true_contexts;;
open Source_positivity_expansion_inherited_carrier;;
open Source_positivity_ambient_root_carrier;;
open Source_positivity_ambient_values;;
open Source_positivity_hole_cases;;
open Source_positivity_hole_members;;
open Source_positivity_hole_arity;;
open Source_positivity_node_sort;;
open Source_positivity_owner_frame;;
open Source_positivity_owner_domain;;
open Source_positivity_forest_depth;;
open Source_positivity_bound_certificate;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_certified_forest;;
open Source_stored_lfp_state;;
open Source_stored_group_selection;;
let SOURCE_POS_AMBIENT_HOLE_MODEL = new_definition
 `source_posAmbientHoleModel S cval env phi rootPhi ctx blocks current roots rows params dt target b <=>
  !slot h. source_nestHoleAt ctx(source_posAncestor rows b)slot=SOME h ==>
   let owner=source_posOwnerAt ctx rows b slot in
   owner<1+LENGTH(source_posForest roots) /\ source_posDepth roots rows owner<source_posDepth roots rows b /\
   source_lfpMember(source_posDatum blocks current rows owner)(source_keyName(source_holeKey h))<
    source_lfpWidth(source_posDatum blocks current rows owner) /\
   (!n. n+LENGTH(source_keyArgs(source_holeKey h))=source_nestArity ctx(source_keyName(source_holeKey h)) ==>
    n=LENGTH(source_lfpIndices(source_posDatum blocks current rows owner)
      (source_lfpMember(source_posDatum blocks current rows owner)(source_keyName(source_holeKey h))))) /\
   source_lfpLevel(source_posDatum blocks current rows owner)(source_posAmbientLevels blocks current rows phi rootPhi owner)=
    Level_eval phi(source_ctxSort ctx) /\
   source_posReadback S cval env phi ctx(source_posAncestor rows b)dt target
    (source_hiAt ctx(LENGTH(source_posAncestor rows b))-1-slot)=
   source_lfpHole S(source_posDatum blocks current rows owner)(source_posAmbientLevels blocks current rows phi rootPhi owner)
    (source_posTrueFrame S cval env phi ctx rows params dt target owner)
    (source_lfpCarrier S(source_posDatum blocks current rows owner)(source_posAmbientLevels blocks current rows phi rootPhi owner)
     (source_posTrueFrame S cval env phi ctx rows params dt target owner))
    (source_lfpMember(source_posDatum blocks current rows owner)(source_keyName(source_holeKey h)))`;;
let SOURCE_POS_AMBIENT_FOREST_HOLE_MODEL = prove
 (`!S env cval phi rootPhi mode blocks current ctx tbl base roots rows params dt target b.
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
   rows=source_posAnnotateForest roots 1 0 /\ 1<=b /\ b<1+LENGTH(source_posForest roots) ==>
   source_posAmbientHoleModel S cval env phi rootPhi ctx blocks current roots rows params dt target b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `rows=source_posAnnotateForest roots 1 0`;
   ASSUME `source_posReadback S cval env phi ctx[]dt target=source_lfpFrame S current rootPhi params(source_lfpCarrier S current rootPhi params)`]) THEN
  ASSUME_TAC(ASSUME `rows=source_posAnnotateForest roots 1 0`) THEN
  ASSUME_TAC(ASSUME `source_posReadback S cval env phi ctx[]dt target=source_lfpFrame S current rootPhi params(source_lfpCarrier S current rootPhi params)`) THEN
  SUBGOAL_THEN `~(b=0)` ASSUME_TAC THENL [ASM_MESON_TAC[LE_1];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFormerSyntax current env /\ source_lfpWidth current=source_lfpMembers current` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_lfpFormerRecords S env cval(APPEND blocks[current])`) THEN
    REWRITE_TAC[SOURCE_LFP_FORMER_RECORDS] THEN DISCH_THEN(MP_TAC o SPEC `current:source_lfp_datum`) THEN
    REWRITE_TAC[MEM_APPEND;MEM;EQ_REFL;SOURCE_LFP_FORMER_RECORD] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`mode:source_mode`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `base:kexpr list`;`roots:source_pos_tree list`;`dt:num`;`target:num->V`]SOURCE_POS_EXPANSION_SELECTED_TRUE_CONTEXTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "true_contexts") THEN
  REWRITE_TAC[SOURCE_POS_AMBIENT_HOLE_MODEL;LET_DEF;LET_END_DEF] THEN
  ASM_REWRITE_TAC[SOURCE_POS_ANCESTOR] THEN MAP_EVERY X_GEN_TAC[`slot:num`;`h:source_nest_hole`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `slot<source_hiAt ctx 0` THENL
   [ASM_REWRITE_TAC[SOURCE_POS_OWNER_AT;SOURCE_POS_DATUM;SOURCE_POS_AMBIENT_LEVELS;SOURCE_POS_TRUE_FRAME;
     SOURCE_POS_DEPTH;SOURCE_POS_NODE_DEPTH;ONE;ADD_CLAUSES;LT_0] THEN
    REWRITE_TAC[GSYM ONE] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `MEM(source_keyName(source_holeKey h))(source_lfpNames current)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_NEST_ROOT_MEMBER THEN
        MAP_EVERY EXISTS_TAC[`source_posAnc(source_posIndexedNode rows b)`;`slot:num`] THEN ASM_REWRITE_TAC[];
        ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED]];
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_POS_ROOT_HOLE_ARITY THEN
      MAP_EVERY EXISTS_TAC[`env:kenv`;`ctx:source_nest_ctx`;`source_posAnc(source_posIndexedNode rows b)`;`slot:num`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_POS_AMBIENT_ROOT_CARRIER THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx 0+(slot-source_hiAt ctx 0)=slot` ASSUME_TAC THENL
   [ASM_MESON_TAC[NOT_LT;SUB_ADD;ADD_SYM];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(REVERSE(source_posAnc(source_posIndexedNode rows b)))(slot-source_hiAt ctx 0)=SOME h`
   ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NEST_ANCESTOR_LOOKUP];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`mode:source_mode`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `base:kexpr list`;`roots:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`;`params:num->V`;`dt:num`;
   `target:num->V`;`b:num`;`slot-source_hiAt ctx 0`;`h:source_nest_hole`]SOURCE_POS_EXPANSION_INHERITED_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SOURCE_POS_OWNER_ORIGIN]) THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(source_posOwner rows b(slot-source_hiAt ctx 0)=0) /\
   MEM(source_posIndexedNode rows(source_posOwner rows b(slot-source_hiAt ctx 0)))(source_posForest roots)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[LE_1];ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_POS_INDEXED_NODE_MEMBER THEN ASM_MESON_TAC[]];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_POS_AMBIENT_LEVELS_NONROOT] THEN
  USE_THEN "true_contexts"(fun th -> STRIP_ASSUME_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF]
   (MATCH_MP(SPEC `source_posIndexedNode rows(source_posOwner rows b(slot-source_hiAt ctx 0))` th)
    (ASSUME `MEM(source_posIndexedNode rows(source_posOwner rows b(slot-source_hiAt ctx 0)))(source_posForest roots)`)))) THEN
  SUBGOAL_THEN `source_posNodeFrame(source_core mode)env ctx(source_posIndexedNode rows(source_posOwner rows b(slot-source_hiAt ctx 0))) /\
   source_posInstNode ctx(source_posIndexedNode rows(source_posOwner rows b(slot-source_hiAt ctx 0)))` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_posBoundCertifiedForest(source_core mode)env ctx tbl base roots` THEN
    REWRITE_TAC[SOURCE_POS_BOUND_CERTIFIED_FOREST;SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST] THEN
    STRIP_TAC THEN ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `rows=source_posAnnotateForest roots 1 0`]) THEN
  ASSUME_TAC(ASSUME `rows=source_posAnnotateForest roots 1 0`) THEN
  ASM_SIMP_TAC[SOURCE_POS_OWNER_AT;SOURCE_POS_DEPTH;SOURCE_POS_AMBIENT_LEVELS_NONROOT] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL[`S:st_ops`;`source_posDatum blocks current rows(source_posOwner rows b(slot-source_hiAt ctx 0))`;
     `env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`roots:source_pos_tree list`;`ctx:source_nest_ctx`;
     `rows:(source_pos_tree#num#num)list`;`b:num`;`slot-source_hiAt ctx 0`;`source_posOwner rows b(slot-source_hiAt ctx 0)`;
     `h:source_nest_hole`;`source_posStackVariables ctx(source_posAnc(source_posIndexedNode rows(source_posOwner rows b(slot-source_hiAt ctx 0))))base`;
     `source_posReadback S cval env phi ctx(source_posAnc(source_posIndexedNode rows(source_posOwner rows b(slot-source_hiAt ctx 0))))dt target`;
     `n:num`]SOURCE_POS_OWNER_HOLE_ARITY) THEN ASM_REWRITE_TAC[SOURCE_POS_DATUM] THEN ASM_MESON_TAC[];
    MP_TAC(SPECL[`S:st_ops`;`source_posDatum blocks current rows(source_posOwner rows b(slot-source_hiAt ctx 0))`;
     `env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`source_core mode`;`ctx:source_nest_ctx`;
     `source_posIndexedNode rows(source_posOwner rows b(slot-source_hiAt ctx 0))`;
     `source_posStackVariables ctx(source_posAnc(source_posIndexedNode rows(source_posOwner rows b(slot-source_hiAt ctx 0))))base`;
     `source_posReadback S cval env phi ctx(source_posAnc(source_posIndexedNode rows(source_posOwner rows b(slot-source_hiAt ctx 0))))dt target`]
      SOURCE_POS_NODE_SORT) THEN ASM_REWRITE_TAC[SOURCE_POS_DATUM;SOURCE_POS_LEVELS]]);;
let source_positivity_ambient_hole_model_theorems=["SOURCE_POS_AMBIENT_FOREST_HOLE_MODEL",SOURCE_POS_AMBIENT_FOREST_HOLE_MODEL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT HOLE MODEL VERIFIED] %s\n%!" name)source_positivity_ambient_hole_model_theorems;;
