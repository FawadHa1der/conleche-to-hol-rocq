(* Actual typed applications of a stored former expose their carrier.
   No nonrecursive, non-Prop, eta, or nonpoint restriction is imposed. *)
open Con_leche;;
open Graded_kernel;;
open Source_hole_slots;;
open Source_hole_values;;
open Source_hole_spines;;
open Source_stored_lfp_former;;
open Source_stored_lfp_data;;
open Source_stored_lfp_parameters;;
open Source_stored_lfp_access;;
open Source_stored_lfp_state;;
open Source_field_towers;;
let SOURCE_LFP_PROJECTION_PARAMETER_SPINE = prove
 (`!S D m phi values.
   SetTheory S /\ source_lfpIndices D m=[] /\
   LENGTH(values:V list)=LENGTH(source_lfpOwnParams D m) /\
   spine_slots S(source_lfpNamedFormer S D m phi)values /\
   st_IsTy S(spine_apps S(source_lfpNamedFormer S D m phi)values) ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
    (\i. st_empty S)(source_lfpOwnParams D m)values /\
   spine_apps S(source_lfpNamedFormer S D m phi)values=
    st_app S(source_lfpCarrier S D phi(source_consValues values(\i. st_empty S))m)
      (source_tupW S(source_lfpIndexLevel D phi m)[])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
    `phi:kname->num`;`\i:num. st_empty S`;`source_lfpOwnParams D m`;`values:V list`;
    `\vs:V list. source_holeFamily S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
      (source_consValues vs(\i. st_empty S))(source_lfpIndices D m)(\indices.
       st_app S(source_lfpCarrier S D phi(source_consValues vs(\i. st_empty S))m)
        (source_tupW S(source_lfpIndexLevel D phi m)indices))`]SOURCE_HOLE_SLOTS_APP) THEN
  REWRITE_TAC[GSYM SOURCE_LFP_NAMED_FORMER] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ST_ISTY_NE_PT];ASM_REWRITE_TAC[SOURCE_HOLE_FAMILY]]);;
let SOURCE_LFP_PROJECTION_CARRIER_CASE = prove
 (`!S D m n phi values major.
   SetTheory S /\ source_lfpCore S D /\ source_lfpParameterCoherence S D /\
   source_nthOption(source_lfpNames D)m=SOME n /\ m<source_lfpWidth D /\
   source_lfpIndices D m=[] /\ LENGTH(values:V list)=LENGTH(source_lfpOwnParams D m) /\
   spine_slots S(source_lfpNamedFormer S D m phi)values /\
   st_IsTy S(spine_apps S(source_lfpNamedFormer S D m phi)values) /\
   st_mem S major(spine_apps S(source_lfpNamedFormer S D m phi)values) ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
    (\i. st_empty S)(source_lfpOwnParams D m)values /\
   source_lfpParamSat S D phi(source_consValues values(\i. st_empty S)) /\
   ?j xs. source_lfpFit S D phi(source_consValues values(\i. st_empty S))
     (source_lfpCarrier S D phi(source_consValues values(\i. st_empty S)))m
     (source_tupW S(source_lfpIndexLevel D phi m)[])j xs /\
    major=source_lfpInjection D phi m j xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`phi:kname->num`;`values:V list`]
    SOURCE_LFP_PROJECTION_PARAMETER_SPINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN STRIP_ASSUME_TAC] THEN
  SUBGOAL_THEN `source_lfpParamSat S D phi(source_consValues values(\i. st_empty S))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_MEMBER_PARAMETER_SAT THEN
    MAP_EVERY EXISTS_TAC[`m:num`;`n:kname`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`phi:kname->num`;
    `source_consValues(values:V list)(\i:num. st_empty S)`;`m:num`;
    `source_tupW S(source_lfpIndexLevel D phi m)[]`;`major:V`]SOURCE_LFP_CORE_CARRIER_CASE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_LFP_INDEX_SPACE] THEN
    ASM_SIMP_TAC[SOURCE_FIELD_TOWER_MEMBERS] THEN EXISTS_TAC `[]:V list` THEN
    ASM_REWRITE_TAC[SOURCE_SPINE_FIT];
    ASM_MESON_TAC[]]);;
let source_projection_carrier_witness_theorems=[
 "SOURCE_LFP_PROJECTION_PARAMETER_SPINE",SOURCE_LFP_PROJECTION_PARAMETER_SPINE;
 "SOURCE_LFP_PROJECTION_CARRIER_CASE",SOURCE_LFP_PROJECTION_CARRIER_CASE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION CARRIER WITNESS VERIFIED] %s\n%!" name)source_projection_carrier_witness_theorems;;
