(* The enclosing hole-frame agreement discharges the extended group
   agreement required to preserve checked constructor return indices. *)
open Con_leche;;
open Source_stored_checked_payload_support;;
open Source_stored_group_closed_agreement;;
open Source_stored_group_slots;;
open Source_hole_frames;;
let SOURCE_LFP_CHECKED_MASK_SUPPORT = prove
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
   source_lfpFieldBounds S D /\ m<source_lfpWidth D /\
   (!rho rho'. rel rho rho' ==> rel rho rho /\ rel rho' rho') /\
   (!rho X. rel rho rho /\ c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X ==> source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho) /\ source_framedTypeAt S cval env phi(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)(hi+LENGTH(grp:(kname#kexpr)list))crest) /\
   source_agreesOff rel(source_closedHoles hi(source_ctxNumParams ctx)hi) ==>
   ?B. (!rho. source_smallAt S(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(B rho)) /\ source_parameterBound(source_ctxNumParams ctx)hi B /\
    source_lfpRowSupport S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds)grp q(\rho. rel rho rho)rel m j(\rho X. B rho)`,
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
   `m:num`;
   `j:num`;
   `fs:kexpr list`;
   `nf:num`;
   `crest:kexpr`;
   `phi:kname->num`;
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
   `rel:(num->V)->(num->V)->bool`]SOURCE_LFP_CHECKED_PAYLOAD_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM SOURCE_LFP_GROUP_FRAME] THEN
    MATCH_MP_TAC SOURCE_LFP_GROUP_CLOSED_AGREE THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_AGREES_OFF];REWRITE_TAC[]]);;
let source_stored_checked_mask_support_theorems=[
 "SOURCE_LFP_CHECKED_MASK_SUPPORT",SOURCE_LFP_CHECKED_MASK_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CHECKED MASK SUPPORT VERIFIED] %s\n%!" name)source_stored_checked_mask_support_theorems;;
