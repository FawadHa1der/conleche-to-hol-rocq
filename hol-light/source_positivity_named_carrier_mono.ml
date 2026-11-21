(* A typed named leaf inherits carrier inclusion at its retained key.
   The accepted nonoccurring index arguments retain exactly one tuple. *)
open Con_leche;;
open Source_stored_key_reading;;
open Source_stored_lfp_state;;
open Source_stored_lfp_signature;;
open Source_nested_telescope_context;;
open Source_hole_spines;;
open Source_hole_frames;;
open Set_theory_tuple;;
open Set_theory_family;;
let SOURCE_POS_NAMED_CARRIER_MONO = prove
 (`!S D env cval m n cv caps phi us ds indices hi k rel.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpFormerRecord S D env cval /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   source_lfpFormerEntry D env m n cv caps /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   cv_lparams cv=source_lfpLparams D /\ LENGTH us=LENGTH(cv_lparams cv) /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ LENGTH indices=LENGTH(source_lfpIndices D m) /\
   ALL(source_frame hi)ds /\
   source_nestedTypedOn S cval env phi rel(hi+k)(mkAppN(EConst n us)(APPEND ds indices)) /\
   ALL(source_constOn S cval env phi rel)(MAP(source_readAt(hi+k))indices) /\
   (!rho rho'. rel rho rho' ==>
    c_tupleLe(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds(source_dropFrame k rho)))
     (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds(source_dropFrame k rho)))(source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds(source_dropFrame k rho')))) ==>
   source_monoOn S cval env phi rel(source_readAt(hi+k)(mkAppN(EConst n us)(APPEND ds indices)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `m<source_lfpWidth D` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_MEMBERS;SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_MONO_ON] THEN MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `st_mem S(source_tupW S(source_lfpIndexLevel D(Level_substFn phi(source_lfpLparams D)us)m)(MAP(\a. interp S cval env(source_readAt(hi+k)a)phi rho)indices))(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds(source_dropFrame k rho))m) /\
   interp S cval env(source_readAt(hi+k)(mkAppN(EConst n us)(APPEND ds indices)))phi rho=st_app S(source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds(source_dropFrame k rho))m)(source_tupW S(source_lfpIndexLevel D(Level_substFn phi(source_lfpLparams D)us)m)(MAP(\a. interp S cval env(source_readAt(hi+k)a)phi rho)indices))` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;
     `cv:constant_val`;`caps:ind_caps`;`phi:kname->num`;`rho:num->V`;`us:klevel list`;`ds:kexpr list`;
     `indices:kexpr list`;`hi:num`;`k:num`]SOURCE_LFP_KEY_CARRIER_READING) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NESTED_TYPED_ON];ASM_REWRITE_TAC[] THEN MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env(source_readAt(hi+k)(mkAppN(EConst n us)(APPEND ds indices)))phi rho'=st_app S(source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds(source_dropFrame k rho'))m)(source_tupW S(source_lfpIndexLevel D(Level_substFn phi(source_lfpLparams D)us)m)(MAP(\a. interp S cval env(source_readAt(hi+k)a)phi rho')indices))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;
     `cv:constant_val`;`caps:ind_caps`;`phi:kname->num`;`rho':num->V`;`us:klevel list`;`ds:kexpr list`;
     `indices:kexpr list`;`hi:num`;`k:num`]SOURCE_LFP_KEY_CARRIER_READING) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NESTED_TYPED_ON];ASM_REWRITE_TAC[] THEN MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `MAP(\a. interp S cval env(source_readAt(hi+k)a)phi rho)indices=
    MAP(\a. interp S cval env(source_readAt(hi+k)a)phi rho')indices` ASSUME_TAC THENL
   [MP_TAC(SPECL[`MAP(source_readAt(hi+k))(indices:kexpr list)`;`S:st_ops`;`cval:kname->(kname->num)->V`;
     `env:kenv`;`phi:kname->num`;`rel:(num->V)->(num->V)->bool`;`rho:num->V`;`rho':num->V`]SOURCE_CONST_MAP_READING) THEN
    ASM_REWRITE_TAC[GSYM MAP_o;o_DEF];ALL_TAC] THEN
  SUBGOAL_THEN `c_tupleLe(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds(source_dropFrame k rho)))
    (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds(source_dropFrame k rho)))(source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds(source_dropFrame k rho')))` MP_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[c_tupleLe;c_famLe;c_subset;GSYM st_mem;GSYM st_app] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `source_tupW S(source_lfpIndexLevel D(Level_substFn phi(source_lfpLparams D)us)m)(MAP(\a. interp S cval env(source_readAt(hi+k)a)phi rho)indices)`) THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[SOURCE_SUBSET_V]);;
let source_positivity_named_carrier_mono_theorems=["SOURCE_POS_NAMED_CARRIER_MONO",SOURCE_POS_NAMED_CARRIER_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY NAMED CARRIER MONO VERIFIED] %s\n%!" name)source_positivity_named_carrier_mono_theorems;;

