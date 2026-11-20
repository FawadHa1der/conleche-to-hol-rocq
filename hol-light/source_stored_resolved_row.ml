(* Actual constructor row support with prior-name provenance retained
   in every recursive field callback. *)
open Con_leche;;
open Source_stored_checked_mask_support;;
open Source_stored_group_relation_frame;;
open Source_stored_group_occurrences;;
open Source_nested_telescope_walk;;
open Source_nested_variable_walk;;
open Source_nested_variable_types;;
open Source_nested_telescope_context;;
open Source_nested_field_leaves;;
open Source_stored_group_relation;;
open Source_stored_lfp_state;;
open Source_nested_resolved_walk;;
let SOURCE_LFP_RESOLVED_ROW_SUPPORT = prove
 (`!S D cv cval env us ds grp hi m j fs nf crest phi r ctx fuel prog st ks nds body st' k q rel outer P prior.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_resolutionCalls prior env r /\ source_constsResolve prior crest /\ source_whnfFrames r env /\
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
   P st /\ source_lfpFormerRecord S D env cval /\ source_ctxFind ctx=Env_find env /\
   hi=source_hiAt ctx(LENGTH(outer:source_nest_hole list)) /\
   prog=APPEND(REVERSE(source_groupNews us ds hi grp))outer /\ q=source_closedOccurrence ctx outer hi /\
   source_nestedRelationFrame S ctx(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))outer hi rel /\
   source_nestedVariableTypes S cval env phi(source_lfpGroupRel S D(Level_substFn phi(source_lfpLparams D)us)grp(source_groupKeyFrame S cval env phi hi ds)rel)(hi+LENGTH grp)crest /\
   (!d rel' e before out. P before /\ source_constsResolve prior e /\ source_nestedRelationFrame S ctx(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))prog d rel' /\
     source_nestedVariableTypes S cval env phi rel' d e /\ source_nestPos r env ctx fuel prog d 0 e before=INR out ==>
     P(SND(SND out)) /\ source_nestedFieldConclusion S cval env phi ctx(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))prog d(FST(SND out))
      (source_closedOccurrence ctx prog d)rel') /\
   source_lfpFieldBounds S D /\ m<source_lfpWidth D /\
   (!rho rho'. rel rho rho' ==> rel rho rho /\ rel rho' rho') /\
   (!rho. rel rho rho ==> source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)) /\
   source_agreesOff rel(source_closedHoles hi(source_ctxNumParams ctx)hi) ==>
   P st' /\ ?B. (!rho. source_smallAt S(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(B rho)) /\ source_parameterBound(source_ctxNumParams ctx)hi B /\
    source_lfpRowSupport S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds)grp q(\rho. rel rho rho)rel m j(\rho X. B rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nestedRelationFrame S ctx(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))prog(hi+LENGTH(grp:(kname#kexpr)list))(source_lfpGroupRel S D(Level_substFn phi(source_lfpLparams D)us)grp(source_groupKeyFrame S cval env phi hi ds)rel)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_GROUP_RELATION_FRAME THEN MAP_EVERY EXISTS_TAC
     [`env:kenv`;`cval:kname->(kname->num)->V`;`outer:source_nest_hole list`;`us:klevel list`;`ds:kexpr list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_closedOccurrence ctx prog(hi+LENGTH(grp:(kname#kexpr)list))=source_lfpGroupOccurrence D grp q` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC SOURCE_LFP_GROUP_OCCURRENCE_SOURCE THEN EXISTS_TAC `env:kenv` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  MP_TAC(SPECL[`nf:num`;`prior:kenv`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;
    `fuel:num`;`prog:source_nest_hole list`;`source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us)`;`P:source_nest_state->bool`;`hi+LENGTH(grp:(kname#kexpr)list)`;`0`;
    `crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`;
    `source_lfpGroupRel S D(Level_substFn phi(source_lfpLparams D)us)grp(source_groupKeyFrame S cval env phi hi ds)rel`]SOURCE_NEST_FIELDS_RESOLVED_STEPS) THEN
  ANTS_TAC THENL [REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ADD_CLAUSES;
   ASSUME `source_closedOccurrence ctx prog(hi+LENGTH(grp:(kname#kexpr)list))=source_lfpGroupOccurrence D grp q`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!rho X. rel rho rho /\ c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X ==>
    source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho) /\
    source_framedTypeAt S cval env phi(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)(hi+LENGTH grp)crest` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(source_lfpGroupRel S D(Level_substFn phi(source_lfpLparams D)us)grp(source_groupKeyFrame S cval env phi hi ds)rel)(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)` ASSUME_TAC THENL
     [REWRITE_TAC[SOURCE_LFP_GROUP_REL] THEN MAP_EVERY EXISTS_TAC[`rho:num->V`;`rho:num->V`;`X:num->V`;`X:num->V`] THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[SOURCE_NESTED_TYPED_ON;SOURCE_NESTED_VARIABLE_TYPED]];ALL_TAC] THEN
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
   `rel:(num->V)->(num->V)->bool`]SOURCE_LFP_CHECKED_MASK_SUPPORT) THEN
  ASM_REWRITE_TAC[]);;
let source_stored_resolved_row_theorems=["SOURCE_LFP_RESOLVED_ROW_SUPPORT",SOURCE_LFP_RESOLVED_ROW_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED RESOLVED ROW VERIFIED] %s\n%!" name)source_stored_resolved_row_theorems;;
