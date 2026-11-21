(* A checked parameter spine reads every installed group hole exactly;
   no inhabitants of the remaining index telescope are required. *)
open Con_leche;;
open Source_fitted_installed_prefix;;
open Source_stored_group_selection;;
open Source_stored_group_values;;
open Source_stored_group_relation;;
open Source_nat_reduction;;
let SOURCE_LFP_FITTED_GROUP_READING = prove
 (`!S D env cval phi us ds hi rho grp.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    rho(source_lfpParams D)(MAP(\a. interp S cval env(source_readAt hi a)phi rho)ds) ==>
   MAP(\p:kname#kexpr. interp S cval env(source_readAt hi(mkAppN(EConst(FST p)us)ds))phi rho)grp=
   source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)
    (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))grp`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_GROUP_VALUES] THEN
  MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `p:kname#kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)(source_lfpMember D(FST(p:kname#kexpr)))=SOME(FST p)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED;MEM_MAP];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN;SPINE_INTERP_APPS;GSYM MAP_o;o_DEF;SOURCE_GROUP_KEY_FRAME] THEN
  MATCH_MP_TAC SOURCE_LFP_INSTALLED_FITTED_PREFIX THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_LFP_COMMON_PARAMETER_BASE THEN MAP_EVERY EXISTS_TAC
   [`env:kenv`;`cval:kname->(kname->num)->V`;`source_lfpMember D(FST(p:kname#kexpr))`;`FST(p:kname#kexpr)`;`rho:num->V`] THEN
  ASM_REWRITE_TAC[GSYM SOURCE_READ_AT]);;
let source_fitted_group_reading_theorems=["SOURCE_LFP_FITTED_GROUP_READING",SOURCE_LFP_FITTED_GROUP_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED GROUP READING VERIFIED] %s\n%!" name)source_fitted_group_reading_theorems;;
