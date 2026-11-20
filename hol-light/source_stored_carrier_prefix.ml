(* Installed former values supply the exact member-hole equations of the
   stored least-fixed-point frame. Canonical replacement needs no separate
   interpretation premise for recursive member names. *)
open Con_leche;;
open Source_stored_lfp_state;;
open Source_stored_group_values;;
open Source_projected_member_metadata;;
let SOURCE_LFP_FRAME_PARAMETERS = prove
 (`!S D phi values base X. LENGTH values=LENGTH(source_lfpParams D) ==>
   list_of_seq(\i. source_lfpFrame S D phi(source_consValues values base)X
    ((LENGTH(source_lfpParams D)+source_lfpMembers D)-1-i))(LENGTH(source_lfpParams D))=values`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`values:V list`;
   `source_memberHoles S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(source_consValues values base)
    (source_lfpMembers D)(source_lfpIndices D)(source_lfpIndexLevel D phi)X`;
   `base:num->V`;`LENGTH(source_lfpParams D)`]SOURCE_PREFIX_PARAMETER_VALUES) THEN
  ASM_REWRITE_TAC[SOURCE_LFP_FRAME;SOURCE_MEMBER_HOLES_LENGTH]);;
let SOURCE_LFP_INSTALLED_PARAMETER_APP = prove
 (`!S D env cval phi us values rho m n.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (\i. st_empty S)(source_lfpParams D)values ==>
   spine_apps S(interp S cval env(EConst n us)phi rho)values=
    source_lfpHole S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))
     (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S)))m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpFormerValues S D env cval /\ source_lfpParameterCoherence S D /\ source_lfpLevelParams D env`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  UNDISCH_TAC `source_lfpFormerValues S D env cval` THEN REWRITE_TAC[SOURCE_LFP_FORMER_VALUES] THEN
  DISCH_THEN(MP_TAC o SPECL[`m:num`;`n:kname`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `cv_lparams cv=source_lfpLparams D` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_LEVEL_PARAMS_LOOKUP];ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env(EConst n us)phi rho=
    source_lfpNamedFormer S D m(Level_substFn phi(source_lfpLparams D)us)` SUBST1_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
      `n:kname`;`us:klevel list`;`CIIndAll cv caps`]INTERP_ECONST_SOME) THEN ASM_REWRITE_TAC[toConstantVal];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_HOLE] THEN MATCH_MP_TAC SOURCE_LFP_NAMED_FORMER_PARAMS THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_PARAMETER_COHERENCE]);;
let SOURCE_LFP_CARRIER_FRAME_PREFIX = prove
 (`!S D env cval phi us values.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (\i. st_empty S)(source_lfpParams D)values ==>
   !n m. source_findIndex n(source_lfpNames D)=SOME m ==>
   spine_apps S(interp S cval env(EConst n us)phi
    (source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))
      (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S)))))
    (list_of_seq(\i. source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))
      (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S)))
      ((LENGTH(source_lfpParams D)+source_lfpMembers D)-1-i))(LENGTH(source_lfpParams D)))=
    source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))
      (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S)))
      ((LENGTH(source_lfpParams D)+source_lfpMembers D)-1-(LENGTH(source_lfpParams D)+m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC[`n:kname`;`m:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(values:V list)=LENGTH(source_lfpParams D) /\ m<source_lfpMembers D /\
    source_nthOption(source_lfpNames D)m=SOME n` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_FIND_INDEX_BOUND;SOURCE_LFP_MEMBERS;SOURCE_FIND_INDEX_NTH];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_LFP_FRAME_PARAMETERS] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
    `us:klevel list`;`values:V list`;
    `source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))
      (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S)))`;
    `m:num`;`n:kname`]SOURCE_LFP_INSTALLED_PARAMETER_APP) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[SOURCE_LFP_FRAME;SOURCE_MEMBER_HOLES_AT;SOURCE_LFP_HOLE]);;
let source_stored_carrier_prefix_theorems=[
 "SOURCE_LFP_FRAME_PARAMETERS",SOURCE_LFP_FRAME_PARAMETERS;
 "SOURCE_LFP_INSTALLED_PARAMETER_APP",SOURCE_LFP_INSTALLED_PARAMETER_APP;
 "SOURCE_LFP_CARRIER_FRAME_PREFIX",SOURCE_LFP_CARRIER_FRAME_PREFIX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CARRIER PREFIX VERIFIED] %s\n%!" name)source_stored_carrier_prefix_theorems;;
