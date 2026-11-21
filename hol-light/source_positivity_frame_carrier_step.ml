(* The direct frame rule uses checked group index agreement, constructor
   induction and stored leastness to obtain inclusion of actual carriers. *)
open Con_leche;;
open Source_positivity_group_fit_mono;;
open Source_positivity_checked_group_context;;
open Source_stored_frame_carrier_mono;;
open Source_stored_frame_hole_mono;;
open Source_stored_lfp_state;;
open Source_parameter_key_context;;
open Source_positivity_monotone_constructors;;
open Set_theory_tuple;;
let SOURCE_POS_FRAME_CARRIER_STEP = prove
 (`!S D env cval phi r ctx prog hi us ds grp n seed ni ty names cs rel.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_lfpFormerRecord S D env cval /\ source_lfpTableShape D /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\
   source_lfpCtorReturnGuards D env /\ source_lfpCtorResults D env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH us=LENGTH(source_lfpLparams D) /\ LENGTH ds=LENGTH(source_lfpParams D) /\
   (!c. MEM c(MAP FST grp) <=> MEM c(source_lfpNames D)) /\
   ALL(source_frame hi)ds /\ source_nthOption(source_lfpNames D)seed=SOME n /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   source_nestGroupCtors ctx(LENGTH ds)(MAP FST grp)=INR cs /\
   source_lfpKeyContext S D env cval phi us ds hi rel /\
   hi=source_hiAt ctx(LENGTH prog) /\ source_posMonoContext S ctx prog hi rel /\
   (!cv nf. MEM(cv,nf)cs ==> source_posCtorMono S cval env phi r ctx(source_posGroupStack ctx prog us ds grp)(hi+LENGTH grp)us ds(MAP FST grp)
    (source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)cv nf) ==>
   !rho rho'. rel rho rho' ==>
   c_tupleLe(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))(source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))(source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
   `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`hi:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;
   `ni:num`;`ty:kexpr`;`names:kname list`;`grp:(kname#kexpr)list`;`rel:(num->V)->(num->V)->bool`]
    SOURCE_POS_CHECKED_GROUP_CONTEXT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!rho rho' X Y m idx j xs. rel rho rho' /\ m<source_lfpWidth D /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho'))Y /\
   c_tupleLe(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X Y /\
   source_lfpFit S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X m idx j xs ==>
   source_lfpFit S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y m idx j xs` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
     `r:source_calls`;`ctx:source_nest_ctx`;`source_posGroupStack ctx prog us ds(grp:(kname#kexpr)list)`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
     `grp:(kname#kexpr)list`;`n:kname`;`seed:num`;`ni:num`;`ty:kexpr`;`names:kname list`;`cs:(constant_val#num)list`;
     `rel:(num->V)->(num->V)->bool`]SOURCE_POS_GROUP_CTORS_FIT_MONO) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_lfpCore S D /\
   source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho) /\ source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_lfpKeyContext S D env cval phi us ds hi rel` THEN
    REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT] THEN DISCH_THEN(X_CHOOSE_THEN `vars:kexpr list` STRIP_ASSUME_TAC) THEN
    ASM_MESON_TAC[SOURCE_LFP_KEY_CONTEXT_AT;SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  SUBGOAL_THEN `!m. m<source_lfpWidth D ==> source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)m=
    source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')m` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_INDEX_TELE_EQ_SPACE THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho'))(source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho'))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CARRIER_TYPED THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))(source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho'))` ASSUME_TAC THENL
   [UNDISCH_TAC `c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho'))(source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho'))` THEN REWRITE_TAC[c_inTupleSpace] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  GEN_REWRITE_TAC DEPTH_CONV[GSYM(ASSUME `hi=source_hiAt ctx(LENGTH(prog:source_nest_hole list))`)] THEN
  MATCH_MP_TAC SOURCE_LFP_FRAME_CARRIER_MONO THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`idx:V`;`j:num`;`xs:V list`] THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL[`rho:num->V`;`rho':num->V`;`source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')`;`source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')`;`m:num`;`idx:V`;`j:num`;`xs:V list`]
   (ASSUME `!rho rho' X Y m idx j xs. rel rho rho' /\ m<source_lfpWidth D /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho'))Y /\
   c_tupleLe(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X Y /\
   source_lfpFit S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X m idx j xs ==>
   source_lfpFit S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y m idx j xs`)) THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REWRITE_TAC[C_TUPLELE_REFL]);;
let source_positivity_frame_carrier_step_theorems=["SOURCE_POS_FRAME_CARRIER_STEP",SOURCE_POS_FRAME_CARRIER_STEP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY FRAME CARRIER STEP VERIFIED] %s\n%!" name)source_positivity_frame_carrier_step_theorems;;

