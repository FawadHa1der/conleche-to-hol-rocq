(* The constructor induction conclusion preserves a complete stored fit,
   including its return index, under the actual ordered group relation. *)
open Con_leche;;
open Source_positivity_monotone_constructors;;
open Source_positivity_key_crest_context;;
open Source_positivity_fit_preservation;;
open Source_positivity_group_derived_fit;;
open Source_stored_group_monotone_relation;;
open Source_parameter_key_context;;
open Source_positivity_monotone_context;;
open Source_nested_variable_types;;
open Source_nested_telescope_context;;
open Source_variable_type_context;;
open Source_stored_ctor_syntax;;
open Source_stored_ctor_return_guards;;
open Source_constants;;
open Source_type_context;;
open Source_hole_spines;;
let SOURCE_POS_CTOR_FIT_MONO = prove
 (`!S D env cval phi r ctx prog hi us ds grp n seed ni ty names cv nf m j fs rel rho rho' X Y idx xs.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpNames D) /\ LENGTH us=LENGTH(source_lfpLparams D) /\
   LENGTH ds=LENGTH(source_lfpParams D) /\
   (!c. MEM c(MAP FST grp) <=> MEM c(source_lfpNames D)) /\
   ALL(source_frame hi)ds /\ source_nthOption(source_lfpNames D)seed=SOME n /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   source_lfpKeyContext S D env cval phi us ds hi rel /\
   source_hiAt ctx(LENGTH prog)=hi+LENGTH grp /\
   source_posMonoContext S ctx prog(hi+LENGTH grp)(source_lfpGroupMonoRel S D(Level_substFn phi(source_lfpLparams D)us)grp(source_groupKeyFrame S cval env phi hi ds)rel) /\
   source_posCtorMono S cval env phi r ctx prog(hi+LENGTH grp)us ds(MAP FST grp)
    (source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)cv nf /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
   source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
   source_lfpCtorReturnGuard D m cv nf /\ source_lfpCtorResult D m j cv nf /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\ rel rho rho' /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho'))Y /\
   c_tupleLe(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X Y /\
   source_lfpFit S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X m idx j xs ==>
   source_lfpFit S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y m idx j xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_posCtorMono S cval env phi r ctx prog(hi+LENGTH grp)us ds(MAP FST grp)
   (source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp)cv nf` THEN
  REWRITE_TAC[SOURCE_POS_CTOR_MONO] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `ctyty:kexpr`(X_CHOOSE_THEN `u:klevel`
   (X_CHOOSE_THEN `ks:source_nest_kind list`(X_CHOOSE_THEN `nds:kexpr list`(X_CHOOSE_THEN `body:kexpr`
    (X_CHOOSE_THEN `ts:source_pos_tree list` STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `cv_lparams cv=source_lfpLparams D /\ source_nameNodup(source_lfpLparams D)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_RETURN_GUARD];ALL_TAC] THEN
  SUBGOAL_THEN
   `source_fvarRange(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=0 /\
    source_bvarBound(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INSTANTIATE_CLOSED THEN ASM_MESON_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX];ALL_TAC] THEN
  SUBGOAL_THEN `(source_lfpGroupMonoRel S D(Level_substFn phi(source_lfpLparams D)us)grp(source_groupKeyFrame S cval env phi hi ds)rel)(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y grp)rho')` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_LFP_GROUP_MONO_REL] THEN
    MAP_EVERY EXISTS_TAC[`rho:num->V`;`rho':num->V`;`X:num->V`;`Y:num->V`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestedVariableTypes S cval env phi(source_lfpGroupMonoRel S D(Level_substFn phi(source_lfpLparams D)us)grp(source_groupKeyFrame S cval env phi hi ds)rel)(hi+LENGTH grp)crest` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_KEY_ORDERED_CREST_CONTEXT THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`r:source_calls`;`n:kname`;`seed:num`;`ni:num`;`ty:kexpr`;`names:kname list`;
     `source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`ctyty:kexpr`;`u:klevel`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN
   `source_framedTypeAt S cval env phi(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)(hi+LENGTH grp)crest /\
    source_framedTypeAt S cval env phi(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y grp)rho')(hi+LENGTH grp)crest` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NESTED_VARIABLE_TYPED;SOURCE_NESTED_TYPED_ON];ALL_TAC] THEN
  SUBGOAL_THEN `source_teleMono S cval env phi(source_lfpGroupMonoRel S D(Level_substFn phi(source_lfpLparams D)us)grp(source_groupKeyFrame S cval env phi hi ds)rel)(source_readFields(hi+LENGTH grp)nds)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE];ALL_TAC] THEN
  SUBGOAL_THEN
   `source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho) /\
    source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_lfpKeyContext S D env cval phi us ds hi rel` THEN
    REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT] THEN DISCH_THEN(X_CHOOSE_THEN `vars:kexpr list` STRIP_ASSUME_TAC) THEN
    ASM_MESON_TAC[SOURCE_LFP_KEY_CONTEXT_AT];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\e. source_fvarRange e<=hi /\ source_bvarBound e=0)ds` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM;SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env phi(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)(source_readFields(hi+LENGTH grp)nds)xs` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cv:constant_val`;`cval:kname->(kname->num)->V`;`env:kenv`;
     `us:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`;`hi:num`;`rho:num->V`;`X:num->V`;`m:num`;`j:num`;
     `fs:kexpr list`;`nf:num`;`crest:kexpr`;`phi:kname->num`;`xs:V list`;`idx:V`;`r:source_calls`;
     `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`ks:source_nest_kind list`;`nds:kexpr list`;
     `body:kexpr`;`ts:source_pos_tree list`]SOURCE_LFP_GROUP_DERIVED_FIT) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env phi(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y grp)rho')(source_readFields(hi+LENGTH grp)nds)xs` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_readFields(hi+LENGTH(grp:(kname#kexpr)list))nds`;`S:st_ops`;
     `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_lfpGroupMonoRel S D(Level_substFn phi(source_lfpLparams D)us)grp(source_groupKeyFrame S cval env phi hi ds)rel`]SOURCE_SPINE_FIT_MONO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cv:constant_val`;`cval:kname->(kname->num)->V`;`env:kenv`;
   `us:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`;`hi:num`;`rho:num->V`;`X:num->V`;`m:num`;`j:num`;
   `fs:kexpr list`;`nf:num`;`crest:kexpr`;`phi:kname->num`;`xs:V list`;`idx:V`;`r:source_calls`;
   `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`ks:source_nest_kind list`;`nds:kexpr list`;
   `body:kexpr`;`ts:source_pos_tree list`;`rho':num->V`;`Y:num->V`]SOURCE_LFP_GROUP_DERIVED_TRANSFER) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[SOURCE_POS_MONO_CONTEXT;SOURCE_AGREES_OFF]);;
let source_positivity_ctor_fit_mono_theorems=["SOURCE_POS_CTOR_FIT_MONO",SOURCE_POS_CTOR_FIT_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CTOR FIT MONO VERIFIED] %s\n%!" name)source_positivity_ctor_fit_mono_theorems;;

