(* Executed mixed constructor fields produce the row support required by
   finite carrier assembly. U4 derives uniformity; sequential field results
   and actual payload bounds remain the induction inputs. *)
open Con_leche;;
open Source_stored_group_constructor_support;;
open Source_stored_group_telescope_bound;;
open Source_stored_group_parameter_bound;;
open Source_stored_group_slots;;
open Source_parameter_bound_transport;;
open Source_stored_row_support;;
open Source_nested_finite_telescope;;
let SOURCE_LFP_CHECKED_ROW_SUPPORT = prove
 (`!S D cv cval env us ds grp hi m j fs nf crest phi r ctx fuel prog st ks nds body st' k q rel.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_whnfFrames r env /\
   source_frame(hi+LENGTH(grp:(kname#kexpr)list))crest /\ source_ctxNumParams ctx<=hi /\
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
   source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_hiAt ctx(LENGTH(prog:source_nest_hole list))=hi+LENGTH(grp:(kname#kexpr)list) /\ source_ctxNumParams ctx+k=hi+LENGTH(grp:(kname#kexpr)list) /\ LENGTH(grp:(kname#kexpr)list)<=k /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))a)(getAppArgs body) /\
   (!i. i<nf /\ ~source_kindOrdinary(source_getDefault ks i SourceOrdinary) ==>
     ~source_structUsedLater(source_closeTelescope nds(hi+LENGTH(grp:(kname#kexpr)list))body)0 i) /\
   source_nestedTelescopeSteps S cval env phi ctx(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))prog(hi+LENGTH(grp:(kname#kexpr)list))nds(source_lfpGroupOccurrence D grp q)(source_lfpGroupRel S D(Level_substFn phi(source_lfpLparams D)us)grp(source_groupKeyFrame S cval env phi hi ds)rel) /\
   source_fieldsBoundOn S cval env phi(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpGroupRel S D(Level_substFn phi(source_lfpLparams D)us)grp(source_groupKeyFrame S cval env phi hi ds)rel)(source_readFields(hi+LENGTH(grp:(kname#kexpr)list))nds) /\
   (!rho rho'. rel rho rho' ==> rel rho rho /\ rel rho' rho') /\
   (!rho X. rel rho rho /\ c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X ==> source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho) /\ source_framedTypeAt S cval env phi(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)(hi+LENGTH(grp:(kname#kexpr)list))crest) /\
   (!rho rho' X Y. rel rho rho' /\ c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X /\ c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho'))Y ==>
    source_agreeOff(source_closedHoles(hi+LENGTH(grp:(kname#kexpr)list))(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list))))(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y grp)rho')) ==>
   ?B. (!rho. source_smallAt S(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(B rho)) /\ source_parameterBound(source_ctxNumParams ctx)hi B /\
    source_lfpRowSupport S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds)grp q(\rho. rel rho rho)rel m j(\rho X. B rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`nf:num`;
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
   `phi:kname->num`;
   `source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us)`;
   `source_lfpGroupOccurrence D grp q`;
   `source_lfpGroupRel S D(Level_substFn phi(source_lfpLparams D)us)grp(source_groupKeyFrame S cval env phi hi ds)rel`]SOURCE_CHECKED_NESTED_FINITE_TELESCOPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `af:num->(num->V)->V` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `source_lfpGroupTelescopeBound S cval env phi D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds)grp(\j. source_kindOrdinary(source_getDefault ks j SourceOrdinary))af(source_readFields(hi+LENGTH(grp:(kname#kexpr)list))nds)` THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SOURCE_LFP_GROUP_TELESCOPE_BOUND_SMALL];
    REWRITE_TAC[SOURCE_PARAMETER_BOUND;SOURCE_LFP_GROUP_TELESCOPE_BOUND] THEN
    MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_LFP_GROUP_PARAMETER_BOUND_EQUAL THEN
    MAP_EVERY EXISTS_TAC[`source_ctxNumParams ctx`;`hi:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_ROW_SUPPORT] THEN MAP_EVERY X_GEN_TAC[`rho:num->V`;`X:num->V`;`idx:V`;`xs:V list`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho) /\ source_framedTypeAt S cval env phi(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)(hi+LENGTH(grp:(kname#kexpr)list))crest` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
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
   `k:num`;
   `q:num->num->bool`;
   `rel:(num->V)->(num->V)->bool`;
   `af:num->(num->V)->V`]SOURCE_LFP_GROUP_CONSTRUCTOR_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[];
    REWRITE_TAC[SOURCE_LFP_GROUP_FRAME] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:V`(X_CHOOSE_THEN `g:V->num#V list#V`
     (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "checked_row_keep"))))) THEN
    MAP_EVERY EXISTS_TAC[`b:V`;`g:V->num#V list#V`] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC[`rho':num->V`;`Y:num->V`] THEN STRIP_TAC THEN
    USE_THEN "checked_row_keep"(MATCH_MP_TAC o SPECL[`rho':num->V`;`Y:num->V`]) THEN ASM_REWRITE_TAC[]]);;
let source_stored_checked_row_support_theorems=[
 "SOURCE_LFP_CHECKED_ROW_SUPPORT",SOURCE_LFP_CHECKED_ROW_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CHECKED ROW SUPPORT VERIFIED] %s\n%!" name)source_stored_checked_row_support_theorems;;
