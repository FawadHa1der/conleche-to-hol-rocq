(* The complete fitted constructor row is unchanged at a compatible
   parameter base, including the different least-carrier tuple supplied
   to its recursive holes. Only stored member coordinates are compared. *)
open Con_leche;;
open Source_stored_fitted_base_transport;;
open Source_stored_candidate_equal;;
open Source_stored_base_carrier;;
open Source_stored_lfp_state;;
open Source_stored_lfp_data;;
open Source_stored_group_values;;
let SOURCE_LFP_CARRIER_BASE_FULL_FIT = prove
 (`!S D env cval m n cv caps values phi base base' idx j xs. SetTheory S /\
   source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   source_lfpFormerEntry D env m n cv caps /\ source_nthOption(source_lfpNames D)m=SOME n /\
   LENGTH(values:V list)=LENGTH(source_lfpParams D) /\
   source_lfpParamSat S D phi(source_consValues values base) ==>
   (source_lfpFit S D phi(source_consValues values base)
     (source_lfpCarrier S D phi(source_consValues values base))m idx j xs <=>
    source_lfpFit S D phi(source_consValues values base')
     (source_lfpCarrier S D phi(source_consValues values base'))m idx j xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;
   `cv:constant_val`;`caps:ind_caps`;`values:V list`;`phi:kname->num`;`base:num->V`;`base':num->V`]
   SOURCE_LFP_FITTED_BASE_TRANSPORT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `m<source_lfpWidth D` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;SOURCE_LFP_MEMBERS;SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `source_lfpFit S D phi(source_consValues values base')
    (source_lfpCarrier S D phi(source_consValues values base))m idx j xs` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_ALL_BASE_FIT THEN MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC SOURCE_LFP_CARRIER_TYPED THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SOURCE_LFP_FIT_CANDIDATE_EQUAL THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_LFP_CARRIER_BASE THEN MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let source_stored_carrier_base_fit_theorems=["SOURCE_LFP_CARRIER_BASE_FULL_FIT",SOURCE_LFP_CARRIER_BASE_FULL_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CARRIER BASE FIT VERIFIED] %s\n%!" name)source_stored_carrier_base_fit_theorems;;
