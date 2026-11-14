(* Actual installed former lookup, with its declared universe substitution,
   identifies the generated major with the constructed stored carrier. *)
open Con_leche;;
open Source_stored_lfp_former;;
open Source_recursor_major_values;;
let SOURCE_LFP_INSTALLED_FORMER_APPLIED = prove
 (`!S D env cval m n cv caps phi us values indices.
   SetTheory S /\ source_lfpFormerValues S D env cval /\
   source_nthOption(source_lfpNames D)m=SOME n /\ Env_find env n=SOME(CIIndAll cv caps) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(cv_lparams cv)us)
    (\i. st_empty S)(source_lfpOwnParams D m)values /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(cv_lparams cv)us)
    (source_consValues values(\i. st_empty S))(source_lfpIndices D m)indices ==>
   spine_apps S(source_projectionHead S cval env phi n us)(APPEND values indices)=
    st_app S(source_lfpCarrier S D(Level_substFn phi(cv_lparams cv)us)
      (source_consValues values(\i. st_empty S))m)
     (source_tupW S(source_lfpIndexLevel D(Level_substFn phi(cv_lparams cv)us)m)indices)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!psi. cval(n:kname)psi=source_lfpNamedFormer S D m psi` ASSUME_TAC THENL
   [UNDISCH_TAC `source_lfpFormerValues S D env cval` THEN REWRITE_TAC[SOURCE_LFP_FORMER_VALUES] THEN
    DISCH_THEN(MP_TAC o SPECL[`m:num`;`n:kname`]) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_projectionHead S cval env phi n us=
   source_lfpNamedFormer S D m(Level_substFn phi(cv_lparams cv)us)` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_PROJECTION_HEAD] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
     `\i:num. st_pt S`;`n:kname`;`us:klevel list`;`CIIndAll cv caps`]INTERP_ECONST_SOME) THEN
    ASM_REWRITE_TAC[toConstantVal];ALL_TAC] THEN
  REWRITE_TAC[SPINE_APPS_APPEND] THEN MATCH_MP_TAC SOURCE_LFP_NAMED_FORMER_APPLIED THEN ASM_REWRITE_TAC[]);;
let SOURCE_GENERATED_STORED_MAJOR_VALUE = prove
 (`!g c d fvs major indices S cval env phi rho D m cv caps.
   SetTheory S /\ source_generationReady g /\ d=LENGTH(source_genPrefix g) /\
   source_genMajor g c d=SOME(fvs,major) /\ LENGTH(indices:V list)=LENGTH fvs /\
   source_lfpFormerValues S D env cval /\
   source_nthOption(source_lfpNames D)m=SOME(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   Env_find env(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))=SOME(CIIndAll cv caps) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
    (\i. st_empty S)(source_lfpOwnParams D m)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
    (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)
      (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))(\i. st_empty S))
    (source_lfpIndices D m)indices ==>
   interp S cval env(source_readAt(d+LENGTH fvs)major)phi(source_consValues indices rho)=
    st_app S(source_lfpCarrier S D
      (Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
      (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)
        (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))(\i. st_empty S))m)
     (source_tupW S(source_lfpIndexLevel D
       (Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))m)indices)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env(source_readAt(d+LENGTH(fvs:kexpr list))major)phi(source_consValues indices rho)=
    spine_apps S(source_projectionHead S cval env phi
      (source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))
      (source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
     (APPEND(MAP(\a. interp S cval env(source_readAt d a)phi rho)
       (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))indices)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_READY_MAJOR_VALUE THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_LFP_INSTALLED_FORMER_APPLIED THEN EXISTS_TAC `caps:ind_caps` THEN ASM_REWRITE_TAC[]);;
let source_recursor_former_value_theorems=[
 "SOURCE_LFP_INSTALLED_FORMER_APPLIED",SOURCE_LFP_INSTALLED_FORMER_APPLIED;
 "SOURCE_GENERATED_STORED_MAJOR_VALUE",SOURCE_GENERATED_STORED_MAJOR_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSOR FORMER VALUE VERIFIED] %s\n%!" name)source_recursor_former_value_theorems;;
