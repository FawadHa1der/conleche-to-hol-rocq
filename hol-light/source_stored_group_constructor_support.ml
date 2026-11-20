(* The actual U4 and return guards combine telescope supports with full
   stored constructor preservation. Only the per-field accessibility
   induction hypotheses remain; no constructor-fit support law is assumed. *)
open Con_leche;;
open Source_stored_group_normal_fit;;
open Source_stored_group_fit_preservation;;
open Source_stored_group_telescope_support;;
open Source_stored_group_telescope_bound;;
open Source_stored_group_slots;;
open Source_recursive_ordinary_readings;;
let SOURCE_LFP_GROUP_CONSTRUCTOR_SUPPORT = prove
 (`!S D cv cval env us ds grp hi rho X m j fs nf crest phi xs idx r ctx fuel prog st ks nds body st' k q rel af.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_whnfFrames r env /\
   source_framedTypeAt S cval env phi(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)(hi+LENGTH(grp:(kname#kexpr)list))crest /\
   source_nestFields(source_nestPos r env ctx fuel)prog(hi+LENGTH(grp:(kname#kexpr)list))nf 0 crest st=INR(ks,(nds,(body,st'))) /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
   source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
   source_lfpCtorReturnGuard D m cv nf /\ source_lfpCtorResult D m j cv nf /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpNames D) /\ source_nameNodup(source_lfpLparams D) /\
   LENGTH(source_lfpLparams D)=LENGTH(cv_lparams cv) /\ LENGTH us=LENGTH(source_lfpLparams D) /\
   LENGTH ds=LENGTH(source_lfpParams D) /\
   (!c. MEM c(MAP FST grp) <=> MEM c(source_lfpNames D)) /\
   ALL(\e. source_fvarRange e<=hi /\ source_bvarBound e=0)ds /\
   source_nestCrest(MAP FST grp)us ds(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)
    (source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
   source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho) /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_hiAt ctx(LENGTH(prog:source_nest_hole list))=hi+LENGTH(grp:(kname#kexpr)list) /\ source_ctxNumParams ctx+k=hi+LENGTH(grp:(kname#kexpr)list) /\ LENGTH(grp:(kname#kexpr)list)<=k /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))a)(getAppArgs body) /\
   (!i. i<nf /\ ~source_kindOrdinary(source_getDefault ks i SourceOrdinary) ==>
     ~source_structUsedLater(source_closeTelescope nds(hi+LENGTH(grp:(kname#kexpr)list))body)0 i) /\
   (!n s s'. source_telescopeAgree k(\j. source_kindOrdinary(source_getDefault ks j SourceOrdinary))n s s' ==> af n s=af n s') /\
   source_teleAcc S cval env phi(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))af 0(source_lfpGroupOccurrence D grp q)
    (source_lfpGroupRel S D(Level_substFn phi(source_lfpLparams D)us)grp(source_groupKeyFrame S cval env phi hi ds)rel)(source_readFields(hi+LENGTH(grp:(kname#kexpr)list))nds) /\ rel rho rho /\
   (!rho' Y. rel rho rho' /\ c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho'))Y ==>
    source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho') /\ source_framedTypeAt S cval env phi(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y grp)rho')(hi+LENGTH(grp:(kname#kexpr)list))crest /\
    source_agreeOff(source_closedHoles(hi+LENGTH(grp:(kname#kexpr)list))(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list))))(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y grp)rho')) /\
   source_lfpFit S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X m idx j xs ==>
   ?b g:V->num#V list#V. c_subset(st_core S)b(source_lfpGroupTelescopeBound S cval env phi D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds)grp(\j. source_kindOrdinary(source_getDefault ks j SourceOrdinary))af(source_readFields(hi+LENGTH(grp:(kname#kexpr)list))nds)rho) /\
    (!z. st_mem S z b ==> source_occAdm(source_lfpGroupOccurrence D grp q)(g z) /\
      source_occHolds S(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)(g z)) /\
    (!rho' Y. rel rho rho' /\ c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho'))Y /\
     (!z. st_mem S z b ==> source_occHolds S(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y grp)rho')(g z)) ==>
     source_lfpFit S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y m idx j xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;
   `D:source_lfp_datum`;
   `cv:constant_val`;
   `cval:kname->(kname->num)->V`;
   `env:kenv`;
   `us:klevel list`;
   `ds:kexpr list`;
   `grp:(kname#kexpr)list`;
   `hi:num`;
   `rho:num->V`;
   `X:num->V`;
   `m:num`;
   `j:num`;
   `fs:kexpr list`;
   `nf:num`;
   `crest:kexpr`;
   `phi:kname->num`;
   `xs:V list`;
   `idx:V`;
   `r:source_calls`;
   `ctx:source_nest_ctx`;
   `fuel:num`;
   `prog:source_nest_hole list`;
   `st:source_nest_state`;
   `ks:source_nest_kind list`;
   `nds:kexpr list`;
   `body:kexpr`;
   `st':source_nest_state`]SOURCE_LFP_GROUP_NORMAL_FIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ordinaryReadings S cval env phi k(\j. source_kindOrdinary(source_getDefault ks j SourceOrdinary))0(source_readFields(hi+LENGTH(grp:(kname#kexpr)list))nds)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`nf:num`;
   `ctx:source_nest_ctx`;
   `r:source_calls`;
   `env:kenv`;
   `fuel:num`;
   `prog:source_nest_hole list`;
   `source_ctxNumParams ctx`;
   `k:num`;
   `crest:kexpr`;
   `st:source_nest_state`;
   `ks:source_nest_kind list`;
   `nds:kexpr list`;
   `body:kexpr`;
   `st':source_nest_state`;
   `S:st_ops`;
   `cval:kname->(kname->num)->V`;
   `env:kenv`;
   `phi:kname->num`]SOURCE_CHECKED_FIELDS_ORDINARY_READINGS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE];ASM_REWRITE_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;
   `cval:kname->(kname->num)->V`;
   `env:kenv`;
   `phi:kname->num`;
   `D:source_lfp_datum`;
   `Level_substFn phi(source_lfpLparams D)us`;
   `source_groupKeyFrame S cval env phi hi ds`;
   `grp:(kname#kexpr)list`;
   `\j. source_kindOrdinary(source_getDefault ks j SourceOrdinary)`;
   `af:num->(num->V)->V`;
   `source_readFields(hi+LENGTH(grp:(kname#kexpr)list))nds`;
   `rho:num->V`;
   `X:num->V`;
   `k:num`;
   `q:num->num->bool`;
   `rel:(num->V)->(num->V)->bool`;
   `xs:V list`]SOURCE_LFP_GROUP_TELESCOPE_SUPPORT) THEN
  REWRITE_TAC[SOURCE_LFP_GROUP_FRAME] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:V`(X_CHOOSE_THEN `g:V->num#V list#V`
    (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "keep_normal_fields"))))) THEN
  MAP_EVERY EXISTS_TAC[`b:V`;`g:V->num#V list#V`] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC[`rho':num->V`;`Y:num->V`] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`rho':num->V`;`Y:num->V`](ASSUME `!rho' Y. rel rho rho' /\ c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho'))Y ==>
    source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho') /\ source_framedTypeAt S cval env phi(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y grp)rho')(hi+LENGTH(grp:(kname#kexpr)list))crest /\
    source_agreeOff(source_closedHoles(hi+LENGTH(grp:(kname#kexpr)list))(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list))))(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y grp)rho')`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env phi(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y grp)rho')(source_readFields(hi+LENGTH(grp:(kname#kexpr)list))nds)xs` ASSUME_TAC THENL
   [USE_THEN "keep_normal_fields"(MATCH_MP_TAC o SPECL[`rho':num->V`;`Y:num->V`]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;
   `D:source_lfp_datum`;
   `cv:constant_val`;
   `cval:kname->(kname->num)->V`;
   `env:kenv`;
   `us:klevel list`;
   `ds:kexpr list`;
   `grp:(kname#kexpr)list`;
   `hi:num`;
   `rho:num->V`;
   `X:num->V`;
   `m:num`;
   `j:num`;
   `fs:kexpr list`;
   `nf:num`;
   `crest:kexpr`;
   `phi:kname->num`;
   `xs:V list`;
   `idx:V`;
   `r:source_calls`;
   `ctx:source_nest_ctx`;
   `fuel:num`;
   `prog:source_nest_hole list`;
   `st:source_nest_state`;
   `ks:source_nest_kind list`;
   `nds:kexpr list`;
   `body:kexpr`;
   `st':source_nest_state`;
   `rho':num->V`;
   `Y:num->V`]SOURCE_LFP_GROUP_FIT_TRANSFER) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `source_hiAt ctx(LENGTH(prog:source_nest_hole list))=hi+LENGTH(grp:(kname#kexpr)list)`]) THEN
  ASM_REWRITE_TAC[ASSUME `source_hiAt ctx(LENGTH(prog:source_nest_hole list))=hi+LENGTH(grp:(kname#kexpr)list)`;LE_REFL] );;
let source_stored_group_constructor_support_theorems=[
 "SOURCE_LFP_GROUP_CONSTRUCTOR_SUPPORT",SOURCE_LFP_GROUP_CONSTRUCTOR_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP CONSTRUCTOR SUPPORT VERIFIED] %s\n%!" name)source_stored_group_constructor_support_theorems;;
