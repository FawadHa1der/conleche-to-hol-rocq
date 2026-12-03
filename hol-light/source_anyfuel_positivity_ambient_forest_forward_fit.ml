(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_positivity_ambient_forest_forward_context;;
open Source_anyfuel_positivity_expansion_selected_node_fit;;
open Source_anyfuel_prefix;;
open Source_positivity_admissible_values;;
open Source_positivity_ambient_values;;
open Source_positivity_container_positive;;
open Source_positivity_expansion_scope;;
open Source_positivity_owner_domain;;
open Source_stored_ctor_results;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_syntax_state;;
open Source_stored_prior_records;;

let SOURCE_ANYFUEL_POS_AMBIENT_FOREST_FORWARD_FIT = prove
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
   let D=source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey (source_posIndexedNode rows b))) in
   (!rho rho'. (source_posAmbientForwardRel S cval env phi rootPhi ctx base blocks current rows params dt target b G) rho rho' ==> !m. m<source_lfpWidth D ==>
    source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey (source_posIndexedNode rows b))))
     (source_groupKeyFrame S cval env phi (source_hiAt ctx(LENGTH(source_posAnc (source_posIndexedNode rows b)))) (source_keyArgs(source_posKey (source_posIndexedNode rows b))) rho)(source_groupKeyFrame S cval env phi (source_hiAt ctx(LENGTH(source_posAnc (source_posIndexedNode rows b)))) (source_keyArgs(source_posKey (source_posIndexedNode rows b))) rho')
     (source_lfpIndices D m)) /\
   (!rho rho' X Y m idx j xs. (source_posAmbientForwardRel S cval env phi rootPhi ctx base blocks current rows params dt target b G) rho rho' /\ m<source_lfpWidth D /\
    c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey (source_posIndexedNode rows b)))))(source_lfpWidth D)
     (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey (source_posIndexedNode rows b))))(source_groupKeyFrame S cval env phi (source_hiAt ctx(LENGTH(source_posAnc (source_posIndexedNode rows b)))) (source_keyArgs(source_posKey (source_posIndexedNode rows b))) rho))X /\
    c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey (source_posIndexedNode rows b)))))(source_lfpWidth D)
     (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey (source_posIndexedNode rows b))))(source_groupKeyFrame S cval env phi (source_hiAt ctx(LENGTH(source_posAnc (source_posIndexedNode rows b)))) (source_keyArgs(source_posKey (source_posIndexedNode rows b))) rho'))Y /\
    c_tupleLe(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey (source_posIndexedNode rows b))))(source_groupKeyFrame S cval env phi (source_hiAt ctx(LENGTH(source_posAnc (source_posIndexedNode rows b)))) (source_keyArgs(source_posKey (source_posIndexedNode rows b))) rho))X Y /\
    source_lfpFit S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey (source_posIndexedNode rows b))))(source_groupKeyFrame S cval env phi (source_hiAt ctx(LENGTH(source_posAnc (source_posIndexedNode rows b)))) (source_keyArgs(source_posKey (source_posIndexedNode rows b))) rho)X m idx j xs ==>
    source_lfpFit S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey (source_posIndexedNode rows b))))(source_groupKeyFrame S cval env phi (source_hiAt ctx(LENGTH(source_posAnc (source_posIndexedNode rows b)))) (source_keyArgs(source_posKey (source_posIndexedNode rows b))) rho')Y m idx j xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(b=0) /\ MEM(source_posIndexedNode rows b)(source_posForest roots)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[LE_1];ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_POS_INDEXED_NODE_MEMBER THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`rootPhi:kname->num`;`mode:source_mode`;`anyFuel:num`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `base:kexpr list`;`roots:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`;`params:num->V`;`dt:num`;
   `target:num->V`;`b:num`;`G:num->num->V->V->bool`]SOURCE_ANYFUEL_POS_AMBIENT_FOREST_FORWARD_CONTEXT) THEN
  ASM_REWRITE_TAC[SOURCE_POS_ANCESTOR] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`mode:source_mode`;`anyFuel:num`;
   `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `base:kexpr list`;`roots:source_pos_tree list`;`source_posIndexedNode rows b`;
   `source_posAmbientForwardRel S cval env phi rootPhi ctx base blocks current rows params dt target b G`]SOURCE_ANYFUEL_POS_EXPANSION_SELECTED_NODE_FIT_MONO) THEN
  ASM_REWRITE_TAC[SOURCE_POS_ANCESTOR]);;
let source_anyfuel_positivity_ambient_forest_forward_fit_theorems=[
 "SOURCE_ANYFUEL_POS_AMBIENT_FOREST_FORWARD_FIT",SOURCE_ANYFUEL_POS_AMBIENT_FOREST_FORWARD_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_positivity_ambient_forest_forward_fit_theorems;;
