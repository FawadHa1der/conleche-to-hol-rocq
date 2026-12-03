(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_positivity_ambient_nonroot_full_trans;;
open Source_anyfuel_prefix;;
open Source_positivity_admissible_values;;
open Source_positivity_ambient_values;;
open Source_positivity_full_trans;;
open Source_positivity_selected_datum;;
open Source_recorded_full_fit_mono;;
open Source_stored_lfp_data;;

let SOURCE_ANYFUEL_POS_AMBIENT_FULL_TRANS = prove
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
   rows=source_posAnnotateForest roots 1 0 /\ b<1+LENGTH(source_posForest roots) /\
   source_lfpFullFitMono S current /\ source_lfpParamSat S current rootPhi params /\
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
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `b=0` THENL
   [REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBST_ALL_TAC(ASSUME `b=0`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_POS_AMBIENT_NODE_ADMISSIBLE;SOURCE_POS_DATUM;SOURCE_POS_AMBIENT_LEVELS;SOURCE_POS_TRUE_FRAME]) THEN
    UNDISCH_TAC `(rho:num->V)=params` THEN DISCH_THEN SUBST_ALL_TAC THEN
    REWRITE_TAC[SOURCE_POS_DATUM;SOURCE_POS_AMBIENT_LEVELS;SOURCE_POS_TRUE_FRAME] THEN
    MATCH_MP_TAC SOURCE_LFP_FULL_FIT_TRANS THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_ANYFUEL_POS_AMBIENT_NONROOT_FULL_TRANS THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC[`mode:source_mode`;`anyFuel:num`;`tbl:source_nest_ctor_nf list`;`roots:source_pos_tree list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LE_1]]);;
let source_anyfuel_positivity_ambient_full_trans_theorems=[
 "SOURCE_ANYFUEL_POS_AMBIENT_FULL_TRANS",SOURCE_ANYFUEL_POS_AMBIENT_FULL_TRANS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_positivity_ambient_full_trans_theorems;;
