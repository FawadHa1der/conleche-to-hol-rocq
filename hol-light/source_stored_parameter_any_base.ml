(* Accepted closed parameter telescopes permit the same fitted vector at
   every lower valuation base, including the graph's fixed empty base. *)
open Con_leche;;
open Source_stored_parameter_frame_fit;;
open Source_raw_field_base;;
open Source_stored_lfp_parameters;;
open Source_stored_lfp_signature;;
let SOURCE_LFP_OWN_PARAMETER_FRAME_BASE = prove
 (`!S D env m n cv caps phi base base' values.
   source_lfpFormerEntry D env m n cv caps /\ source_lfpParameterCoherence S D /\
   source_nthOption(source_lfpNames D)m=SOME n /\ LENGTH(values:V list)=LENGTH(source_lfpParams D) /\
   source_lfpParamSat S D phi(source_consValues values base) ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi base'(source_lfpOwnParams D m)values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`n:kname`;`phi:kname->num`;
    `source_consValues(values:V list)base`]SOURCE_LFP_PARAMETER_SAT_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `oldbase:num->V`(X_CHOOSE_THEN `oldvalues:V list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `oldvalues:V list=values` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC SOURCE_CONS_VALUES_VECTOR_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC[`oldbase:num->V`;`base:num->V`] THEN
    ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  MP_TAC(SPECL[`source_lfpOwnParams D m`;`0`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
    `phi:kname->num`;`oldbase:num->V`;`base':num->V`]SOURCE_RAW_FIELDS_AGREE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LT] THEN ASM_MESON_TAC[SOURCE_LFP_MEMBER_PARAMETER_BOUNDS];ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `values:V list`) THEN ASM_REWRITE_TAC[]);;
let SOURCE_LFP_PARAMETER_FRAME_BASE = prove
 (`!S D env m n cv caps phi base base' values.
   source_lfpFormerEntry D env m n cv caps /\ source_lfpParameterCoherence S D /\
   source_nthOption(source_lfpNames D)m=SOME n /\ LENGTH(values:V list)=LENGTH(source_lfpParams D) /\
   source_lfpParamSat S D phi(source_consValues values base) ==>
   source_lfpParamSat S D phi(source_consValues values base')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_LFP_MEMBER_PARAMETER_SAT THEN MAP_EVERY EXISTS_TAC[`m:num`;`n:kname`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC SOURCE_LFP_OWN_PARAMETER_FRAME_BASE THEN
  MAP_EVERY EXISTS_TAC[`env:kenv`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`base:num->V`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_stored_parameter_any_base_theorems=[
 "SOURCE_LFP_OWN_PARAMETER_FRAME_BASE",SOURCE_LFP_OWN_PARAMETER_FRAME_BASE;
 "SOURCE_LFP_PARAMETER_FRAME_BASE",SOURCE_LFP_PARAMETER_FRAME_BASE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED PARAMETER ANY BASE VERIFIED] %s\n%!" name)source_stored_parameter_any_base_theorems;;
