(* The existing constructor operator supplies the stored fibre law outright.
   Per-row accessibility constructs its retained core without an external
   monotonicity, closed-tuple, or carrier-presentation premise. *)
open Con_leche;;
open Source_recursive_carrier;;
open Source_stored_lfp_access;;
open Source_recorded_lfp_data;;
let SOURCE_RECORDED_LFP_FIBRE = prove
 (`!S cval env ctx iws p outs phi params. SetTheory S ==>
   source_lfpFibre S(source_recordedLfpData S cval env ctx iws p outs)phi params`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_LFP_FIBRE] THEN
  X_GEN_TAC `X:num->V` THEN DISCH_TAC THEN MAP_EVERY X_GEN_TAC[`m:num`;`idx:V`;`x:V`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_RECORDED_LFP_OPERATOR;SOURCE_OPERATOR_FIBRE;SOURCE_BLOCK_FIBRE_MEMBERS] THEN
  REWRITE_TAC[SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT;SOURCE_RECORDED_LFP_DATA;
   SOURCE_LFP_FIELDS;SOURCE_LFP_RESULTS;SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV;
   SOURCE_LFP_INDEXLEVEL;SOURCE_LFP_INJECTION] THEN MESON_TAC[]);;
let SOURCE_RECORDED_LFP_ACCESSIBLE = prove
 (`!S cval env ctx iws p outs phi params ord af. SetTheory S /\
   source_recursiveRows S cval env phi params(Level_eval phi(source_ctxSort ctx))
    (LENGTH(source_ctxNames ctx))(source_contextIndices ctx)(iws phi)
    (\m. source_fieldTower S cval env phi params(iws phi m)(source_contextIndices ctx m))
    (source_recordedFields ctx p outs)(source_recordedResults ctx p outs)ord af ==>
   source_lfpAccessible S(source_recordedLfpData S cval env ctx iws p outs)phi params`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_LFP_ACCESSIBLE;SOURCE_RECORDED_LFP_FRAME_BASE] THEN
  REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_LEVEL;SOURCE_LFP_SORT;
   SOURCE_LFP_WIDTH;SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV;SOURCE_LFP_INDEX_SPACE;
   SOURCE_LFP_INDICES;SOURCE_LFP_INDEXLEVEL;SOURCE_LFP_FIELDS;SOURCE_LFP_RESULTS;
   SOURCE_LFP_FRAME;SOURCE_LFP_MEMBERS;SOURCE_LFP_NAMES;GSYM SOURCE_CANDIDATE_FRAME] THEN
  EXISTS_TAC `source_recursiveOperatorBound S cval env phi params(Level_eval phi(source_ctxSort ctx))
    (LENGTH(source_ctxNames ctx))(source_contextIndices ctx)(iws phi)
    (\m. source_fieldTower S cval env phi params(iws phi m)(source_contextIndices ctx m))
    (source_recordedFields ctx p outs)ord af` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RECURSIVE_OPERATOR_BOUND_SMALL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_RECURSIVE_FIT_ACC THEN ASM_REWRITE_TAC[]]);;
let SOURCE_RECORDED_LFP_CORE = prove
 (`!S cval env ctx iws p outs. SetTheory S /\
   (!phi params. source_lfpParamSat S(source_recordedLfpData S cval env ctx iws p outs)phi params ==>
     ?ord af. source_recursiveRows S cval env phi params(Level_eval phi(source_ctxSort ctx))
      (LENGTH(source_ctxNames ctx))(source_contextIndices ctx)(iws phi)
      (\m. source_fieldTower S cval env phi params(iws phi m)(source_contextIndices ctx m))
      (source_recordedFields ctx p outs)(source_recordedResults ctx p outs)ord af) ==>
   source_lfpCore S(source_recordedLfpData S cval env ctx iws p outs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_CORE] THEN
  MAP_EVERY X_GEN_TAC[`phi:kname->num`;`params:num->V`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`phi:kname->num`;`params:num->V`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ord:num->num->num->bool`(X_CHOOSE_THEN `af:num->num->num->(num->V)->V` ASSUME_TAC)) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_LFP_OPERATOR;SOURCE_RECORDED_LFP_FRAME_BASE] THEN
    REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_LEVEL;SOURCE_LFP_SORT;
     SOURCE_LFP_WIDTH;SOURCE_LFP_INDEX_SPACE;SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV;
     SOURCE_LFP_INDEXLEVEL;SOURCE_LFP_INDICES;SOURCE_LFP_FRAME;SOURCE_LFP_MEMBERS;SOURCE_LFP_NAMES;
     GSYM SOURCE_CANDIDATE_FRAME] THEN MATCH_MP_TAC SOURCE_RECURSIVE_OPERATOR_MAPS THEN
    MAP_EVERY EXISTS_TAC[`ord:num->num->num->bool`;`af:num->num->num->(num->V)->V`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_RECORDED_LFP_ACCESSIBLE THEN
    MAP_EVERY EXISTS_TAC[`ord:num->num->num->bool`;`af:num->num->num->(num->V)->V`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_RECORDED_LFP_FIBRE THEN ASM_REWRITE_TAC[]]);;
let source_recorded_lfp_core_theorems=[
 "SOURCE_RECORDED_LFP_FIBRE",SOURCE_RECORDED_LFP_FIBRE;
 "SOURCE_RECORDED_LFP_ACCESSIBLE",SOURCE_RECORDED_LFP_ACCESSIBLE;
 "SOURCE_RECORDED_LFP_CORE",SOURCE_RECORDED_LFP_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED LFP CORE VERIFIED] %s\n%!" name)source_recorded_lfp_core_theorems;;
