(* Once the actual common parameter vector is fitted, its lower base is
   irrelevant to both stored index domains and the primitive carrier.
   This joins occurrence key frames to the graph's fixed empty base. *)
open Con_leche;;
open Source_stored_parameter_any_base;;
open Source_stored_base_frames;;
open Source_stored_base_carrier;;
open Source_stored_lfp_state;;
open Source_stored_lfp_signature;;
open Source_stored_group_values;;
let SOURCE_LFP_FITTED_BASE_TRANSPORT = prove
 (`!S D env cval m n cv caps values phi base base'. SetTheory S /\
   source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   source_lfpFormerEntry D env m n cv caps /\ source_nthOption(source_lfpNames D)m=SOME n /\
   LENGTH(values:V list)=LENGTH(source_lfpParams D) /\
   source_lfpParamSat S D phi(source_consValues values base) ==>
   source_lfpParamSat S D phi(source_consValues values base') /\
   source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
    (source_consValues values base)(source_consValues values base')(source_lfpIndices D m) /\
   source_lfpIndexSpace S D phi(source_consValues values base)m=
    source_lfpIndexSpace S D phi(source_consValues values base')m /\
   source_lfpCarrier S D phi(source_consValues values base)m=
    source_lfpCarrier S D phi(source_consValues values base')m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpParameterCoherence S D /\ source_lfpFormerSyntax D env /\ m<source_lfpMembers D`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_NTH_OPTION_RUN;SOURCE_LFP_MEMBERS];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpParamSat S D phi(source_consValues values base')` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_PARAMETER_FRAME_BASE THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`base:num->V`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REPEAT CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
   MATCH_MP_TAC SOURCE_LFP_INDICES_BASE THEN EXISTS_TAC `env:kenv` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   MATCH_MP_TAC SOURCE_LFP_INDEX_SPACE_BASE THEN EXISTS_TAC `env:kenv` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   MATCH_MP_TAC SOURCE_LFP_CARRIER_BASE THEN MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`] THEN
   REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let source_stored_fitted_base_transport_theorems=["SOURCE_LFP_FITTED_BASE_TRANSPORT",SOURCE_LFP_FITTED_BASE_TRANSPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED FITTED BASE TRANSPORT VERIFIED] %s\n%!" name)source_stored_fitted_base_transport_theorems;;
