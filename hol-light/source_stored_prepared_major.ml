(* The original major and the prepared constructor denote the same stored
   injection, even when the original major is the proof point. *)
open Con_leche;;
open Source_stored_injection_law;;
open Source_stored_group_values;;
open Source_claims;;
open Source_certified_spine;;
let SOURCE_LFP_POINT_MAJOR_SORT = prove
 (`!S D phi params m idx.
   SetTheory S /\ m<source_lfpWidth D /\ st_mem S idx(source_lfpIndexSpace S D phi params m) /\
   st_mem S(st_pt S)(st_app S(source_lfpCarrier S D phi params m)idx) ==>
   source_lfpLevel D phi=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `source_lfpLevel D phi=0` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_lfpLevel D phi`;`source_lfpWidth D`;`source_lfpIndexSpace S D phi params`;
    `source_lfpCarrier S D phi params`;`m:num`;`idx:V`]SOURCE_FAMILY_POINT_FREE) THEN
  ASM_SIMP_TAC[SOURCE_LFP_CARRIER_TYPED]);;
let SOURCE_LFP_PREPARED_MAJOR_VALUE = prove
 (`!S D psi params m idx j xs cval env phi rho d Gamma major prepared.
   SetTheory S /\ source_lfpInjectionLaw S D /\ m<source_lfpWidth D /\
   st_mem S idx(source_lfpIndexSpace S D psi params m) /\
   st_mem S(interp S cval env(source_readAt d major)phi rho)(st_app S(source_lfpCarrier S D psi params m)idx) /\
   source_redClaim S cval env phi d major prepared /\ source_iotaGood S cval env phi d Gamma rho major /\
   GSat S cval env Gamma phi rho /\ GradedDenoted S cval env(source_readAt d major)phi rho /\
   interp S cval env(source_readAt d prepared)phi rho=source_lfpInjection D psi m j xs ==>
   interp S cval env(source_readAt d major)phi rho=source_lfpInjection D psi m j xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `interp S cval env(source_readAt d major)phi rho=st_pt S` THENL
   [SUBGOAL_THEN `source_lfpLevel D psi=0` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_LFP_POINT_MAJOR_SORT THEN MAP_EVERY EXISTS_TAC[`S:st_ops`;`params:num->V`;`m:num`;`idx:V`] THEN
      ASM_MESON_TAC[];ALL_TAC] THEN
    UNDISCH_TAC `source_lfpInjectionLaw S D` THEN REWRITE_TAC[SOURCE_LFP_INJECTION_LAW] THEN
    DISCH_THEN(MP_TAC o SPECL[`psi:kname->num`;`m:num`;`j:num`;`xs:V list`]) THEN
    ASM_REWRITE_TAC[SOURCE_INJECTION] THEN MESON_TAC[];
    MP_TAC(ASSUME `source_redClaim S cval env phi d major prepared`) THEN
    REWRITE_TAC[SOURCE_RED_CLAIM] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[SOURCE_IOTA_GOOD];ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o SPECL[`Gamma:kexpr list`;`rho:num->V`]))) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_IOTA_GOOD];ASM_MESON_TAC[]]]);;
let source_stored_prepared_major_theorems=["SOURCE_LFP_POINT_MAJOR_SORT",SOURCE_LFP_POINT_MAJOR_SORT;
 "SOURCE_LFP_PREPARED_MAJOR_VALUE",SOURCE_LFP_PREPARED_MAJOR_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED PREPARED MAJOR VERIFIED] %s\n%!" name)source_stored_prepared_major_theorems;;
