(* A fitted stored parameter frame determines the actual parameter vector.
   Closed raw parameter domains then recover fitting at its chosen base. *)
open Con_leche;;
open Source_prefix_values;;
open Source_raw_field_base;;
open Source_closed_field_weakening;;
open Source_stored_lfp_parameters;;
open Source_stored_lfp_signature;;
let SOURCE_CONS_VALUES_VECTOR_INJECTIVE = prove
 (`!xs ys base base'. LENGTH(xs:V list)=LENGTH(ys:V list) /\
   source_consValues xs base=source_consValues ys base' ==> xs=ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LIST_EQ] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL[`xs:V list`;`base:num->V`;`i:num`]SOURCE_CONS_VALUES_INDEX) THEN
  MP_TAC(SPECL[`ys:V list`;`base':num->V`;`i:num`]SOURCE_CONS_VALUES_INDEX) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_LFP_MEMBER_PARAMETER_BOUNDS = prove
 (`!D env m n cv caps. source_lfpFormerEntry D env m n cv caps ==>
   source_rawTelescopeBounds 0 0(source_lfpOwnParams D m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_CLOSED_WITH_PARAMS] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_MK_PIS_FIELD_BOUNDS THEN
  EXISTS_TAC `source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv))` THEN
  ASM_REWRITE_TAC[LE_0]);;
let SOURCE_LFP_PARAMETER_FRAME_FIT = prove
 (`!S D env m n cv caps phi base values.
   source_lfpFormerEntry D env m n cv caps /\ source_lfpParameterCoherence S D /\
   source_nthOption(source_lfpNames D)m=SOME n /\ LENGTH(values:V list)=LENGTH(source_lfpParams D) /\
   source_lfpParamSat S D phi(source_consValues values base) ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi base(source_lfpParams D)values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`n:kname`;`phi:kname->num`;
    `source_consValues(values:V list)base`]SOURCE_LFP_PARAMETER_SAT_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `oldbase:num->V`(X_CHOOSE_THEN `oldvalues:V list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `oldvalues:V list=values` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC SOURCE_CONS_VALUES_VECTOR_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC[`oldbase:num->V`;`base:num->V`] THEN
    ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  MP_TAC(SPECL[`source_lfpOwnParams D m`;`0`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
    `phi:kname->num`;`oldbase:num->V`;`base:num->V`]SOURCE_RAW_FIELDS_AGREE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LT] THEN ASM_MESON_TAC[SOURCE_LFP_MEMBER_PARAMETER_BOUNDS];ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `values:V list`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `source_lfpParameterCoherence S D` THEN REWRITE_TAC[SOURCE_LFP_PARAMETER_COHERENCE] THEN
  DISCH_THEN(MP_TAC o SPECL[`m:num`;`n:kname`;`phi:kname->num`;`base:num->V`;`values:V list`]) THEN
  ASM_REWRITE_TAC[]);;
let source_stored_parameter_frame_fit_theorems=[
 "SOURCE_CONS_VALUES_VECTOR_INJECTIVE",SOURCE_CONS_VALUES_VECTOR_INJECTIVE;
 "SOURCE_LFP_MEMBER_PARAMETER_BOUNDS",SOURCE_LFP_MEMBER_PARAMETER_BOUNDS;
 "SOURCE_LFP_PARAMETER_FRAME_FIT",SOURCE_LFP_PARAMETER_FRAME_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED PARAMETER FRAME FIT VERIFIED] %s\n%!" name)source_stored_parameter_frame_fit_theorems;;
