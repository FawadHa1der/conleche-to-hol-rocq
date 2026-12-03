(* The actual recorded table retains full fit monotonicity, including
   arbitrary returned indices, from its already constructed raw row support. *)
open Con_leche;;
open Source_recursive_full_fit_mono;;
open Source_recorded_lfp_data;;
open Source_stored_lfp_data;;
let SOURCE_LFP_FULL_FIT_MONO = new_definition
 `source_lfpFullFitMono S D <=> !phi params X Y m idx j xs.
   source_lfpParamSat S D phi params /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)X /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)Y /\
   c_tupleLe(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)X Y /\
   m<source_lfpWidth D /\ source_lfpFit S D phi params X m idx j xs ==>
   source_lfpFit S D phi params Y m idx j xs`;;
let SOURCE_RECORDED_FULL_FIT_MONO = prove
 (`!S cval env ctx iws p outs. SetTheory S /\
   (!phi params. source_lfpParamSat S(source_recordedLfpData S cval env ctx iws p outs)phi params ==>
     ?ord af. source_recursiveRows S cval env phi params(Level_eval phi(source_ctxSort ctx))
      (LENGTH(source_ctxNames ctx))(source_contextIndices ctx)(iws phi)
      (\m. source_fieldTower S cval env phi params(iws phi m)(source_contextIndices ctx m))
      (source_recordedFields ctx p outs)(source_recordedResults ctx p outs)ord af) ==>
   source_lfpFullFitMono S(source_recordedLfpData S cval env ctx iws p outs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_FULL_FIT_MONO] THEN
  MAP_EVERY X_GEN_TAC[`phi:kname->num`;`params:num->V`;`X:num->V`;`Y:num->V`;`m:num`;`idx:V`;`j:num`;`xs:V list`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`phi:kname->num`;`params:num->V`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ord:num->num->num->bool`(X_CHOOSE_THEN `af:num->num->num->(num->V)->V` ASSUME_TAC)) THEN
  UNDISCH_TAC `source_lfpFit S(source_recordedLfpData S cval env ctx iws p outs)phi params X m idx j xs` THEN
  REWRITE_TAC[SOURCE_LFP_FIT;SOURCE_RECORDED_LFP_FRAME_BASE;SOURCE_RECORDED_LFP_DATA;
   SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV;SOURCE_LFP_INDEXLEVEL;SOURCE_LFP_FIELDS;SOURCE_LFP_RESULTS] THEN
  DISCH_THEN(X_CHOOSE_TAC `fs:kexpr list`) THEN EXISTS_TAC `fs:kexpr list` THEN
  MATCH_MP_TAC SOURCE_RECURSIVE_FULL_FIT_MONO THEN MAP_EVERY EXISTS_TAC
   [`Level_eval phi(source_ctxSort ctx)`;`\m. source_fieldTower S cval env phi params(iws phi m)(source_contextIndices ctx m)`;
    `ord:num->num->num->bool`;`af:num->num->num->(num->V)->V`;`X:num->V`] THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_LEVEL;SOURCE_LFP_SORT;
   SOURCE_LFP_WIDTH;SOURCE_LFP_INDEX_SPACE;SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV;SOURCE_LFP_INDEXLEVEL;SOURCE_LFP_INDICES]) THEN
  ASM_REWRITE_TAC[]);;
let source_recorded_full_fit_mono_theorems=["SOURCE_RECORDED_FULL_FIT_MONO",SOURCE_RECORDED_FULL_FIT_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED FULL FIT MONO VERIFIED] %s\n%!" name)source_recorded_full_fit_mono_theorems;;
