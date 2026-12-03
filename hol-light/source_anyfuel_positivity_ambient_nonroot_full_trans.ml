(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_positivity_ambient_forest_forward_fit;;
open Source_anyfuel_prefix;;
open Source_positivity_admissible_values;;
open Source_positivity_ambient_forward_relation;;
open Source_positivity_ambient_values;;
open Source_positivity_container_positive;;
open Source_positivity_expansion_scope;;
open Source_positivity_selected_datum;;
open Source_stored_ctor_results;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_syntax_state;;
open Source_stored_frame_full_trans;;
open Source_stored_prior_records;;

let SOURCE_ANYFUEL_POS_AMBIENT_NONROOT_FULL_TRANS = prove
 (`!S env cval phi rootPhi mode anyFuel blocks current ctx tbl base roots rows params dt target b G.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!k. source_callsSound S cval env phi(source_pureKnot mode k)) /\
   source_lfpFormerRecords S env cval(APPEND blocks[current]) /\
   source_lfpStoredRecords S env cval blocks /\ source_posExpansionScope env blocks(source_ctxNames ctx) /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\ ALL(source_posPositiveContainerKey ctx)(source_posForest roots) /\ source_lfpTableShape current /\
   source_lfpConstructorCoverage S env blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage env cval blocks /\ source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_ctxFind ctx=Env_find env /\ source_lfpNames current=source_ctxNames ctx /\ LENGTH base=source_hiAt ctx 0 /\
   LENGTH(source_ctxParams ctx)=LENGTH(source_lfpParams current) /\ source_lfpLevel current rootPhi=Level_eval phi(source_ctxSort ctx) /\
   source_posBoundCertifiedForest(source_pureKnot mode anyFuel)env ctx tbl base roots /\
   ALL(source_posLeafKey ctx)(source_posForest roots) /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   GSat S cval env(source_variableContext base)phi(source_posReadback S cval env phi ctx[]dt target) /\
   source_posReadback S cval env phi ctx[]dt target=source_lfpFrame S current rootPhi params(source_lfpCarrier S current rootPhi params) /\
   rows=source_posAnnotateForest roots 1 0 /\ 1<=b /\ b<1+LENGTH(source_posForest roots) /\
   (!owner m idx z. G owner m idx z ==>
    st_mem S z(st_app S(source_lfpCarrier S(source_posDatum blocks current rows owner)(source_posAmbientLevels blocks current rows phi rootPhi owner)
     (source_posTrueFrame S cval env phi ctx rows params dt target owner)m)idx)) ==>
   let D=source_posDatum blocks current rows b in
   let psi=source_posAmbientLevels blocks current rows phi rootPhi b in
   let targetFrame=source_posTrueFrame S cval env phi ctx rows params dt target b in
   !rho X m idx j xs.
    source_posAmbientNodeAdmissible S cval env phi rootPhi ctx base blocks current rows params dt target b G rho /\
    c_inTupleSpace(st_core S)(source_lfpLevel D psi)(source_lfpWidth D)(source_lfpIndexSpace S D psi targetFrame)X /\
    c_tupleLe(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D psi targetFrame)X(source_lfpCarrier S D psi targetFrame) /\
    m<source_lfpWidth D /\ source_lfpFit S D psi rho X m idx j xs ==>
    source_lfpFit S D psi targetFrame(source_lfpCarrier S D psi targetFrame)m idx j xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(b=0)` ASSUME_TAC THENL [ASM_MESON_TAC[LE_1];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`rootPhi:kname->num`;`mode:source_mode`;`anyFuel:num`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `base:kexpr list`;`roots:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`;`params:num->V`;`dt:num`;
   `target:num->V`;`b:num`;`G:num->num->V->V->bool`]SOURCE_ANYFUEL_POS_AMBIENT_FOREST_FORWARD_FIT) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2(LABEL_TAC "indices")(LABEL_TAC "fits")) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`X:num->V`;`m:num`;`idx:V`;`j:num`;`xs:V list`] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_posAmbientNodeAdmissible S cval env phi rootPhi ctx base blocks current (source_posAnnotateForest roots 1 0) params dt target b G rho` THEN
  ASM_REWRITE_TAC[SOURCE_POS_AMBIENT_NODE_ADMISSIBLE;SOURCE_POS_ANCESTOR] THEN
  DISCH_THEN(X_CHOOSE_THEN `sigma:num->V` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `source_posAmbientForwardRel S cval env phi rootPhi ctx base blocks current rows params dt target b G sigma
   (source_posReadback S cval env phi ctx(source_posAnc(source_posIndexedNode rows b))dt target)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_POS_AMBIENT_FORWARD_REL;SOURCE_POS_ANCESTOR];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `rows=source_posAnnotateForest roots 1 0`]) THEN
  ASSUME_TAC(ASSUME `rows=source_posAnnotateForest roots 1 0`) THEN
  MP_TAC(SPECL[`S:st_ops`;`source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey(source_posIndexedNode rows b)))`;`Level_substFn phi(source_lfpLparams(source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey(source_posIndexedNode rows b)))))(source_keyLevels(source_posKey(source_posIndexedNode rows b)))`;
   `source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows b))))(source_keyArgs(source_posKey(source_posIndexedNode rows b)))sigma`;`source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows b))))(source_keyArgs(source_posKey(source_posIndexedNode rows b)))(source_posReadback S cval env phi ctx(source_posAnc(source_posIndexedNode rows b))dt target)`;
   `X:num->V`;`m:num`;`idx:V`;`j:num`;`xs:V list`]SOURCE_LFP_FRAME_FULL_TRANS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REMOVE_THEN "indices"(MP_TAC o SPECL[`sigma:num->V`;`source_posReadback S cval env phi ctx(source_posAnc(source_posIndexedNode rows b))dt target`]) THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC[`Y:num->V`;`Z:num->V`;`mm:num`;`ii:V`;`jj:num`;`ys:V list`] THEN STRIP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `rows=source_posAnnotateForest roots 1 0`]) THEN
      ASSUME_TAC(ASSUME `rows=source_posAnnotateForest roots 1 0`) THEN
      REMOVE_THEN "fits"(MP_TAC o SPECL[`sigma:num->V`;`source_posReadback S cval env phi ctx(source_posAnc(source_posIndexedNode rows b))dt target`;`Y:num->V`;`Z:num->V`;
       `mm:num`;`ii:V`;`jj:num`;`ys:V list`]) THEN ASM_REWRITE_TAC[];
      ALL_TAC;
      ALL_TAC;
      ALL_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_POS_DATUM;SOURCE_POS_AMBIENT_LEVELS;SOURCE_POS_TRUE_FRAME;SOURCE_POS_ANCESTOR;
     ASSUME `~(b=0)`]) THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[SOURCE_POS_DATUM;SOURCE_POS_AMBIENT_LEVELS;SOURCE_POS_TRUE_FRAME;SOURCE_POS_ANCESTOR]]);;
let source_anyfuel_positivity_ambient_nonroot_full_trans_theorems=[
 "SOURCE_ANYFUEL_POS_AMBIENT_NONROOT_FULL_TRANS",SOURCE_ANYFUEL_POS_AMBIENT_NONROOT_FULL_TRANS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_positivity_ambient_nonroot_full_trans_theorems;;
