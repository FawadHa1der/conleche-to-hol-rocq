(* Read the installed named application at its actual parameter base.
   Parameter/index fits come from grading, and the primitive carrier base
   conversion is derived from the stored source companions. *)
open Con_leche;;
open Source_stored_named_fit;;
open Source_stored_base_carrier;;
open Source_stored_lfp_state;;
open Source_stored_lfp_former;;
open Source_stored_lfp_parameters;;
open Source_stored_lfp_signature;;
open Source_field_towers;;
let SOURCE_LFP_NAMED_CARRIER_READING = prove
 (`!S D env cval m n cv caps phi rho us args indices base.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpFormerRecord S D env cval /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   source_lfpFormerEntry D env m n cv caps /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH us=LENGTH(cv_lparams cv) /\ LENGTH args=LENGTH(source_lfpParams D) /\ LENGTH indices=LENGTH(source_lfpIndices D m) /\
   GradedDenoted S cval env(mkAppN(EConst n us)(APPEND args indices))phi rho /\
   ~(interp S cval env(mkAppN(EConst n us)(APPEND args indices))phi rho=st_pt S) ==>
   source_lfpParamSat S D(Level_substFn phi(cv_lparams cv)us)(source_consValues(MAP(\a. interp S cval env a phi rho)args)base) /\
   st_mem S(source_tupW S(source_lfpIndexLevel D(Level_substFn phi(cv_lparams cv)us)m)(MAP(\a. interp S cval env a phi rho)indices))
    (source_lfpIndexSpace S D(Level_substFn phi(cv_lparams cv)us)(source_consValues(MAP(\a. interp S cval env a phi rho)args)base)m) /\
   interp S cval env(mkAppN(EConst n us)(APPEND args indices))phi rho=
    st_app S(source_lfpCarrier S D(Level_substFn phi(cv_lparams cv)us)(source_consValues(MAP(\a. interp S cval env a phi rho)args)base)m)
     (source_tupW S(source_lfpIndexLevel D(Level_substFn phi(cv_lparams cv)us)m)(MAP(\a. interp S cval env a phi rho)indices))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
   `phi:kname->num`;`rho:num->V`;`us:klevel list`;`args:kexpr list`;`indices:kexpr list`;`base:num->V`]SOURCE_LFP_NAMED_FULL_FIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
   `phi:kname->num`;`rho:num->V`;`us:klevel list`;`args:kexpr list`;`indices:kexpr list`;`\i:num. st_empty S`]SOURCE_LFP_NAMED_FULL_FIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpParamSat S D(Level_substFn phi(cv_lparams cv)us)(source_consValues(MAP(\a. interp S cval env a phi rho)args)base) /\
    source_lfpParamSat S D(Level_substFn phi(cv_lparams cv)us)(source_consValues(MAP(\a. interp S cval env a phi rho)args)(\i. st_empty S))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SOURCE_LFP_MEMBER_PARAMETER_SAT THEN MAP_EVERY EXISTS_TAC[`m:num`;`n:kname`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_LFP_INDEX_SPACE] THEN ASM_SIMP_TAC[SOURCE_FIELD_TOWER_MEMBERS] THEN
    EXISTS_TAC `MAP(\a. interp S cval env a phi rho)(indices:kexpr list)` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpCarrier S D(Level_substFn phi(cv_lparams cv)us)(source_consValues(MAP(\a. interp S cval env a phi rho)args)base)m=
    source_lfpCarrier S D(Level_substFn phi(cv_lparams cv)us)(source_consValues(MAP(\a. interp S cval env a phi rho)args)(\i. st_empty S))m` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CARRIER_BASE THEN MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`] THEN
    ASM_REWRITE_TAC[LENGTH_MAP] THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;SOURCE_LFP_MEMBERS];ALL_TAC] THEN
  SUBGOAL_THEN `!psi. cval(n:kname)psi=source_lfpNamedFormer S D m psi` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_VALUES];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find env n=SOME(CIIndAll cv caps)` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
   `n:kname`;`us:klevel list`;`CIIndAll cv caps`]INTERP_ECONST_SOME) THEN
  ASM_REWRITE_TAC[toConstantVal] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SPINE_INTERP_APPS;MAP_APPEND;SPINE_APPS_APPEND] THEN
  MATCH_MP_TAC SOURCE_LFP_NAMED_FORMER_APPLIED THEN ASM_REWRITE_TAC[]);;
let source_stored_named_reading_theorems=["SOURCE_LFP_NAMED_CARRIER_READING",SOURCE_LFP_NAMED_CARRIER_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED NAMED READING VERIFIED] %s\n%!" name)source_stored_named_reading_theorems;;
