(* Checked common parameter fitting identifies the installed named prefix
   at any valuation base, even when its remaining index domain is empty. *)
open Con_leche;;
open Source_stored_parameter_frame_fit;;
open Source_stored_carrier_prefix;;
open Source_stored_base_carrier;;
open Source_stored_base_frames;;
open Source_container_index_agreement;;
let SOURCE_LFP_COMMON_PARAMETER_BASE = prove
 (`!S D env cval m n phi base base' values.
   source_lfpFormerRecord S D env cval /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi base(source_lfpParams D)values ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi base'(source_lfpParams D)values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?cv caps. source_lfpFormerEntry D env m n cv caps`
   (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX];ALL_TAC] THEN
  SUBGOAL_THEN `!rho values. source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi rho(source_lfpOwnParams D m)values <=>
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi rho(source_lfpParams D)values` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_PARAMETER_COHERENCE];ALL_TAC] THEN
  MP_TAC(SPECL[`source_lfpOwnParams D m`;`0`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
    `phi:kname->num`;`base:num->V`;`base':num->V`]SOURCE_RAW_FIELDS_AGREE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LT] THEN ASM_MESON_TAC[SOURCE_LFP_MEMBER_PARAMETER_BOUNDS];
    DISCH_THEN(MP_TAC o SPEC `values:V list`) THEN ASM_REWRITE_TAC[]]);;
let SOURCE_LFP_INSTALLED_HOLE_BASE = prove
 (`!S D env cval phi values base base' m.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   LENGTH(values:V list)=LENGTH(source_lfpParams D) /\ m<source_lfpMembers D /\
   source_lfpParamSat S D phi(source_consValues values base) /\
   source_lfpParamSat S D phi(source_consValues values base') ==>
   source_lfpHole S D phi(source_consValues values base)(source_lfpCarrier S D phi(source_consValues values base))m=
   source_lfpHole S D phi(source_consValues values base')(source_lfpCarrier S D phi(source_consValues values base'))m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpCarrier S D phi(source_consValues(values:V list)base)m=
    source_lfpCarrier S D phi(source_consValues values base')m` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CARRIER_BASE THEN MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_LFP_HOLE] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM]SOURCE_TELE_EQ_HOLE) THEN
  MATCH_MP_TAC SOURCE_LFP_INDICES_BASE THEN EXISTS_TAC `env:kenv` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD]);;
let SOURCE_LFP_INSTALLED_FITTED_PREFIX = prove
 (`!S D env cval phi us values rho base m n.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    base(source_lfpParams D)values ==>
   spine_apps S(interp S cval env(EConst n us)phi rho)values=
    source_lfpHole S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values base)
     (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values base))m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (\i. st_empty S)(source_lfpParams D)values` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_COMMON_PARAMETER_BASE THEN MAP_EVERY EXISTS_TAC
     [`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;`base:num->V`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
   `phi:kname->num`;`us:klevel list`;`values:V list`;`rho:num->V`;`m:num`;`n:kname`]
    SOURCE_LFP_INSTALLED_PARAMETER_APP) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SOURCE_LFP_INSTALLED_HOLE_BASE THEN MAP_EVERY EXISTS_TAC
   [`env:kenv`;`cval:kname->(kname->num)->V`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_LFP_PARAMS_FITTED;SOURCE_NTH_OPTION_RUN;SOURCE_LFP_MEMBERS]);;
let source_fitted_installed_prefix_theorems=[
 "SOURCE_LFP_COMMON_PARAMETER_BASE",SOURCE_LFP_COMMON_PARAMETER_BASE;
 "SOURCE_LFP_INSTALLED_HOLE_BASE",SOURCE_LFP_INSTALLED_HOLE_BASE;
 "SOURCE_LFP_INSTALLED_FITTED_PREFIX",SOURCE_LFP_INSTALLED_FITTED_PREFIX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED INSTALLED PREFIX VERIFIED] %s\n%!" name)source_fitted_installed_prefix_theorems;;
