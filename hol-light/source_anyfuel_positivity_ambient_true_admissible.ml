(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_admissible_carrier_holes;;
open Source_anyfuel_positivity_expansion_inherited_carrier;;
open Source_anyfuel_positivity_expansion_selected_true_contexts;;
open Source_anyfuel_prefix;;
open Source_hole_frames;;
open Source_positivity_admissible_values;;
open Source_positivity_ambient_root_carrier;;
open Source_positivity_ambient_values;;
open Source_positivity_container_positive;;
open Source_positivity_expansion_scope;;
open Source_positivity_forest_depth;;
open Source_positivity_hole_cases;;
open Source_positivity_hole_members;;
open Source_positivity_owner_domain;;
open Source_positivity_owner_frame;;
open Source_positivity_selected_datum;;
open Source_positivity_true_admissible;;
open Source_stored_ctor_results;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_syntax_state;;
open Source_stored_group_selection;;
open Source_stored_lfp_state;;
open Source_stored_prior_records;;

let SOURCE_ANYFUEL_POS_AMBIENT_TRUE_ADMISSIBLE = prove
 (`!S env cval phi rootPhi mode anyFuel blocks current ctx tbl base roots rows params dt target b G.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!k. source_callsSound S cval env phi(source_pureKnot mode k)) /\
   source_lfpFormerRecords S env cval(APPEND blocks[current]) /\
   source_lfpStoredRecords S env cval blocks /\ source_posExpansionScope env blocks(source_ctxNames ctx) /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\ ALL(source_posPositiveContainerKey ctx)(source_posForest roots) /\ source_lfpTableShape current /\
   source_lfpConstructorCoverage S env blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage env cval blocks /\ source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_ctxFind ctx=Env_find env /\ source_lfpNames current=source_ctxNames ctx /\ LENGTH base=source_hiAt ctx 0 /\
   source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx tbl base roots /\
   ALL(source_posLeafKey ctx)(source_posForest roots) /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   GSat S cval env(source_variableContext base)phi(source_posReadback S cval env phi ctx[]dt target) /\
   source_posReadback S cval env phi ctx[]dt target=source_lfpFrame S current rootPhi params(source_lfpCarrier S current rootPhi params) /\
   rows=source_posAnnotateForest roots 1 0 /\ b<1+LENGTH(source_posForest roots) /\
   (!owner m idx y. owner<1+LENGTH(source_posForest roots) /\ source_posDepth roots rows owner<source_posDepth roots rows b /\
    m<source_lfpWidth(source_posDatum blocks current rows owner) /\
    st_mem S idx(source_lfpIndexSpace S(source_posDatum blocks current rows owner)(source_posAmbientLevels blocks current rows phi rootPhi owner)
     (source_posTrueFrame S cval env phi ctx rows params dt target owner)m) /\
    st_mem S y(st_app S(source_lfpCarrier S(source_posDatum blocks current rows owner)(source_posAmbientLevels blocks current rows phi rootPhi owner)
     (source_posTrueFrame S cval env phi ctx rows params dt target owner)m)idx) ==> G owner m idx y) ==>
   source_posAmbientNodeAdmissible S cval env phi rootPhi ctx base blocks current rows params dt target b G
    (source_posTrueFrame S cval env phi ctx rows params dt target b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `rows=source_posAnnotateForest roots 1 0`;
   ASSUME `source_posReadback S cval env phi ctx[]dt target=source_lfpFrame S current rootPhi params(source_lfpCarrier S current rootPhi params)`]) THEN
  ASSUME_TAC(ASSUME `rows=source_posAnnotateForest roots 1 0`) THEN
  ASSUME_TAC(ASSUME `source_posReadback S cval env phi ctx[]dt target=source_lfpFrame S current rootPhi params(source_lfpCarrier S current rootPhi params)`) THEN
  ASM_CASES_TAC `b=0` THENL
   [ASM_REWRITE_TAC[SOURCE_POS_AMBIENT_NODE_ADMISSIBLE;SOURCE_POS_TRUE_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `1<=b /\ MEM(source_posIndexedNode rows b)(source_posForest roots)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[LE_1];ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_POS_INDEXED_NODE_MEMBER THEN ASM_MESON_TAC[LE_1]];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`mode:source_mode`;`anyFuel:num`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `base:kexpr list`;`roots:source_pos_tree list`;`dt:num`;`target:num->V`]SOURCE_ANYFUEL_POS_EXPANSION_SELECTED_TRUE_CONTEXTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `source_posIndexedNode rows b`) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_POS_AMBIENT_NODE_ADMISSIBLE;SOURCE_POS_TRUE_FRAME;SOURCE_POS_ANCESTOR] THEN
  EXISTS_TAC `source_posReadback S cval env phi ctx(source_posAnc(source_posIndexedNode rows b))dt target` THEN
  ASM_REWRITE_TAC[SOURCE_POS_AMBIENT_ADMISSIBLE_VALUES;SOURCE_POS_ANCESTOR;SOURCE_AGREE_OFF] THEN
  MAP_EVERY X_GEN_TAC[`slot:num`;`h:source_nest_hole`] THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ASM_CASES_TAC `slot<source_hiAt ctx 0` THENL
   [SUBGOAL_THEN `source_lfpWidth current=source_lfpMembers current` ASSUME_TAC THENL
     [MP_TAC(ASSUME `source_lfpFormerRecords S env cval(APPEND blocks[current])`) THEN
      REWRITE_TAC[SOURCE_LFP_FORMER_RECORDS] THEN DISCH_THEN(MP_TAC o SPEC `current:source_lfp_datum`) THEN
      REWRITE_TAC[MEM_APPEND;MEM;EQ_REFL;SOURCE_LFP_FORMER_RECORD] THEN MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `source_lfpMember current(source_keyName(source_holeKey h))<source_lfpWidth current` ASSUME_TAC THENL
     [SUBGOAL_THEN `MEM(source_keyName(source_holeKey h))(source_lfpNames current)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_NEST_ROOT_MEMBER THEN
        MAP_EVERY EXISTS_TAC[`source_posAnc(source_posIndexedNode rows b)`;`slot:num`] THEN ASM_REWRITE_TAC[];
        MP_TAC(SPECL[`current:source_lfp_datum`;`source_keyName(source_holeKey h)`]SOURCE_LFP_MEMBER_SELECTED) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]];ALL_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`current:source_lfp_datum`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rootPhi:kname->num`;
     `ctx:source_nest_ctx`;`source_posAnc(source_posIndexedNode rows b)`;`params:num->V`;`dt:num`;`target:num->V`;
     `slot:num`;`h:source_nest_hole`]SOURCE_POS_AMBIENT_ROOT_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[SOURCE_POS_OWNER_AT;SOURCE_POS_DATUM;SOURCE_POS_AMBIENT_LEVELS;SOURCE_POS_TRUE_FRAME] THEN
    MATCH_MP_TAC SOURCE_LFP_HOLE_ADMISSIBLE_TRUE THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[SOURCE_POS_DEPTH;SOURCE_POS_DATUM;SOURCE_POS_AMBIENT_LEVELS;
     SOURCE_POS_TRUE_FRAME;SOURCE_POS_NODE_DEPTH;LT_0;ONE;ADD_CLAUSES] THEN ASM_MESON_TAC[];
    SUBGOAL_THEN `source_hiAt ctx 0+(slot-source_hiAt ctx 0)=slot` ASSUME_TAC THENL
     [ASM_MESON_TAC[NOT_LT;SUB_ADD;ADD_SYM];ALL_TAC] THEN
    SUBGOAL_THEN `source_nthOption(REVERSE(source_posAnc(source_posIndexedNode rows b)))(slot-source_hiAt ctx 0)=SOME h`
     ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NEST_ANCESTOR_LOOKUP];ALL_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`mode:source_mode`;`anyFuel:num`;
     `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
     `base:kexpr list`;`roots:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`;`params:num->V`;`dt:num`;
     `target:num->V`;`b:num`;`slot-source_hiAt ctx 0`;`h:source_nest_hole`]SOURCE_ANYFUEL_POS_EXPANSION_INHERITED_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(source_posOwner rows b(slot-source_hiAt ctx 0)=0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_POS_OWNER_ORIGIN;LE_1];ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `rows=source_posAnnotateForest roots 1 0`]) THEN
    ASSUME_TAC(ASSUME `rows=source_posAnnotateForest roots 1 0`) THEN
    ASM_SIMP_TAC[SOURCE_POS_OWNER_AT;SOURCE_POS_AMBIENT_LEVELS_NONROOT] THEN MATCH_MP_TAC SOURCE_LFP_HOLE_ADMISSIBLE_TRUE THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[SOURCE_POS_DEPTH;SOURCE_POS_AMBIENT_LEVELS_NONROOT] THEN ASM_MESON_TAC[SOURCE_POS_OWNER_ORIGIN]]);;
let source_anyfuel_positivity_ambient_true_admissible_theorems=[
 "SOURCE_ANYFUEL_POS_AMBIENT_TRUE_ADMISSIBLE",SOURCE_ANYFUEL_POS_AMBIENT_TRUE_ADMISSIBLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_positivity_ambient_true_admissible_theorems;;
