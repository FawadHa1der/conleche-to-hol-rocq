(* A typed nonpoint named application supplies common parameter fits.
   Every restored mutual member then is its installed carrier hole. *)
open Con_leche;;
open Source_stored_carrier_prefix;;
open Source_stored_parameter_fits;;
let SOURCE_NAMED_GROUP_READBACK_VALUES = prove
 (`!S D env cval phi rho us args rest grp m n.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   LENGTH us=LENGTH(source_lfpLparams D) /\ LENGTH args=LENGTH(source_lfpParams D) /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\
   GradedDenoted S cval env(mkAppN(EConst n us)(APPEND args rest))phi rho /\
   ~(interp S cval env(mkAppN(EConst n us)(APPEND args rest))phi rho=st_pt S) ==>
   MAP(\p:kname#kexpr. interp S cval env(mkAppN(EConst(FST p)us)args)phi rho)grp=
   source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
    (source_consValues(MAP(\a. interp S cval env a phi rho)args)(\i. st_empty S))
    (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)
     (source_consValues(MAP(\a. interp S cval env a phi rho)args)(\i. st_empty S)))grp`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?cv caps. source_lfpFormerEntry D env m n cv caps /\ cv_lparams cv=source_lfpLparams D`
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX;SOURCE_LFP_FORMER_ENTRY;SOURCE_LFP_LEVEL_PARAMS_LOOKUP];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (Level_substFn phi(source_lfpLparams D)us)(\i. st_empty S)(source_lfpParams D)
     (MAP(\a. interp S cval env a phi rho)args)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
      `m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`phi:kname->num`;`rho:num->V`;
      `us:klevel list`;`args:kexpr list`;`rest:kexpr list`;`\i:num. st_empty S`]SOURCE_LFP_NAMED_COMMON_FIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_GROUP_VALUES] THEN MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `p:kname#kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM(FST(p:kname#kexpr))(source_lfpNames D)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)(source_lfpMember D(FST(p:kname#kexpr)))=SOME(FST p)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED];ALL_TAC] THEN
  REWRITE_TAC[SPINE_INTERP_APPS] THEN MATCH_MP_TAC SOURCE_LFP_INSTALLED_PARAMETER_APP THEN ASM_REWRITE_TAC[]);;
let source_named_group_readback_theorems=["SOURCE_NAMED_GROUP_READBACK_VALUES",SOURCE_NAMED_GROUP_READBACK_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NAMED GROUP READBACK VERIFIED] %s\n%!" name)source_named_group_readback_theorems;;
