(* Index tuple packing is a semantic representation choice, independent of
   the source sort and constructor payload encoding. Positive packing
   retains arbitrary index values without a universe-bound assumption. *)
open Con_leche;;
open Source_recorded_lfp_data;;
open Source_fitted_index_projection;;
let SOURCE_POSITIVE_INDEX_LEVELS = new_definition
 `source_positiveIndexLevels (phi:kname->num)(m:num)=1`;;
let SOURCE_POSITIVE_INDEX_PROJECTION = prove
 (`!S w xs. SetTheory S /\ ~(w=0) ==>
   source_projList S(LENGTH(xs:V list))(source_tupW S w xs)=xs`,
  SIMP_TAC[SOURCE_TUP_W;SOURCE_PROJ_LIST_TOWER]);;
let SOURCE_POSITIVE_INDEX_INJECTIVE = prove
 (`!S w xs ys. SetTheory S /\ ~(w=0) /\
   source_tupW S w xs=source_tupW S w ys ==> xs=ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_tupW S w xs=source_tupW S w ys` THEN
  ASM_REWRITE_TAC[SOURCE_TUP_W] THEN ASM_MESON_TAC[SOURCE_TOWER_INJECTIVE]);;
let SOURCE_RECORDED_PACKING_SOURCE_DATA = prove
 (`!S cval env ctx iws jws p outs.
   let D=source_recordedLfpData S cval env ctx iws p outs in
   let E=source_recordedLfpData S cval env ctx jws p outs in
   source_lfpNames D=source_lfpNames E /\ source_lfpLparams D=source_lfpLparams E /\
   source_lfpSort D=source_lfpSort E /\ source_lfpParams D=source_lfpParams E /\
   source_lfpOwnParams D=source_lfpOwnParams E /\ source_lfpIndices D=source_lfpIndices E /\
   source_lfpFields D=source_lfpFields E /\ source_lfpResults D=source_lfpResults E /\
   source_lfpInjection D=source_lfpInjection E /\
   (!phi params. source_lfpLevel D phi=source_lfpLevel E phi /\
    (source_lfpParamSat S D phi params <=> source_lfpParamSat S E phi params))`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_LFP_LEVEL;SOURCE_LFP_PARAM_SAT;SOURCE_RECORDED_LFP_DATA;
    SOURCE_LFP_NAMES;SOURCE_LFP_LPARAMS;SOURCE_LFP_SORT;SOURCE_LFP_PARAMS;SOURCE_LFP_OWNPARAMS;
    SOURCE_LFP_INDICES;SOURCE_LFP_FIELDS;SOURCE_LFP_RESULTS;SOURCE_LFP_INJECTION;
    SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV]);;
let source_positive_index_packing_theorems=[
 "SOURCE_POSITIVE_INDEX_PROJECTION",SOURCE_POSITIVE_INDEX_PROJECTION;
 "SOURCE_POSITIVE_INDEX_INJECTIVE",SOURCE_POSITIVE_INDEX_INJECTIVE;
 "SOURCE_RECORDED_PACKING_SOURCE_DATA",SOURCE_RECORDED_PACKING_SOURCE_DATA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVE INDEX PACKING VERIFIED] %s\n%!" name)source_positive_index_packing_theorems;;
