(* Full constructor fits, including the returned index, are preserved by
   an actual instantiated frame derivation along its checked hole relation. *)
open Con_leche;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_simultaneous_mono;;
open Source_positivity_monotone_constructors;;
open Source_positivity_group_fit_mono;;
open Source_positivity_checked_group_context;;
open Source_positivity_frame_monotone;;
open Source_positivity_group_prefix;;
open Source_stored_group_selection;;
open Source_stored_lfp_state;;
open Source_positivity_tree;;
let SOURCE_POS_INST_FRAME_ORIGIN = prove
 (`!r env ctx prog us ds grp ts.
   source_posInstDeriv r env ctx(SourcePosFrame prog us ds grp)ts ==>
   ?n cty cs ty.
    source_posGroupInstances ctx prog us ds grp /\
    source_nestGrowGroup ctx(source_hiAt ctx(LENGTH prog))us ds(source_nestFrameMates ctx n)[(n,cty)]=INR grp /\
    source_nestGroupCtors ctx(LENGTH ds)(MAP FST grp)=INR cs /\
    source_call_infer r env(source_hiAt ctx(LENGTH prog))
      (mkAppN(EConst(FST(source_getDefault grp 0(NAnon,ESort LZero)))us)ds)=INR ty /\
    source_posInstDeriv r env ctx(SourcePosCtors(source_posGroupStack ctx prog us ds grp)
     (source_hiAt ctx(LENGTH prog)+LENGTH grp)us ds(MAP FST grp)
     (source_mapIdx(\i p. EFVar(source_hiAt ctx(LENGTH prog)+i)(SND p))grp)cs)ts`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV[SOURCE_POS_INST_DERIV_CASES] THEN
  REWRITE_TAC[distinctness "source_pos_judgement";injectivity "source_pos_judgement"] THEN MESON_TAC[]);;
let SOURCE_POS_INST_FRAME_FIT_MONO = prove
 (`!S env cval blocks phi r ctx prog hi us ds grp ts D rel.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_lfpStoredRecords S env cval blocks /\ source_posFormerScope env blocks(source_ctxNames ctx) /\
   source_lfpShapeCoverage blocks /\ source_lfpCtorSyntaxCoverage env blocks /\
   source_lfpCtorReturnGuardCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_posInstDeriv r env ctx(SourcePosFrame prog us ds grp)ts /\
   source_lfpFormerRecord S D env cval /\ source_lfpTableShape D /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\
   source_lfpCtorReturnGuards D env /\ source_lfpCtorResults D env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH us=LENGTH(source_lfpLparams D) /\ LENGTH ds=LENGTH(source_lfpParams D) /\
   (!c. MEM c(MAP FST grp) <=> MEM c(source_lfpNames D)) /\
   ALL(source_frame hi)ds /\ source_lfpKeyContext S D env cval phi us ds hi rel /\
   hi=source_hiAt ctx(LENGTH prog) /\ source_posMonoContext S ctx prog hi rel ==>
   (!rho rho'. rel rho rho' ==> !m. m<source_lfpWidth D ==>
    source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
     (source_groupKeyFrame S cval env phi hi ds rho)(source_groupKeyFrame S cval env phi hi ds rho')
     (source_lfpIndices D m)) /\
   (!rho rho' X Y m idx j xs. rel rho rho' /\ m<source_lfpWidth D /\
    c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
     (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X /\
    c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
     (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho'))Y /\
    c_tupleLe(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X Y /\
    source_lfpFit S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X m idx j xs ==>
    source_lfpFit S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y m idx j xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
   `us:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`;`ts:source_pos_tree list`]SOURCE_POS_INST_FRAME_ORIGIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `cty:kexpr`(X_CHOOSE_THEN `cs:(constant_val#num)list`
   (X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_nthOption(grp:(kname#kexpr)list)0=SOME(n,cty) /\ MEM n(MAP FST grp)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_nestFrameMates ctx n`;`ctx:source_nest_ctx`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;
     `us:klevel list`;`ds:kexpr list`;`n:kname`;`cty:kexpr`;`grp:(kname#kexpr)list`]SOURCE_POS_GROUP_HEAD) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `MEM n(source_lfpNames D)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`n:kname`]SOURCE_LFP_MEMBER_SELECTED) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ni. source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,cty)` (X_CHOOSE_TAC `ni:num`) THENL
   [UNDISCH_TAC `source_posGroupInstances ctx prog us ds grp` THEN REWRITE_TAC[SOURCE_POS_GROUP_INSTANCES] THEN
    DISCH_THEN(MP_TAC o SPEC `(n:kname,cty:kexpr)`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ASM_REWRITE_TAC[FST;SND]];ALL_TAC] THEN
  SUBGOAL_THEN `!cv nf. MEM(cv,nf)cs ==>
    source_posCtorMono S cval env phi r ctx(source_posGroupStack ctx prog us ds grp)
     (hi+LENGTH grp)us ds(MAP FST grp)(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)cv nf` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
     `SourcePosCtors(source_posGroupStack ctx prog us ds grp)(source_hiAt ctx(LENGTH prog)+LENGTH grp)us ds(MAP FST grp)
      (source_mapIdx(\i p:kname#kexpr. EFVar(source_hiAt ctx(LENGTH prog)+i)(SND p))grp)cs`;
     `ts:source_pos_tree list`]SOURCE_POS_INST_DERIV_MONO) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`blocks:source_lfp_datum list`]) THEN
    ASM_REWRITE_TAC[SOURCE_POS_MONO_J];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
   `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`hi:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;
   `ni:num`;`cty:kexpr`;`source_nestFrameMates ctx n`;`grp:(kname#kexpr)list`;`rel:(num->V)->(num->V)->bool`]
    SOURCE_POS_CHECKED_GROUP_CONTEXT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
   `r:source_calls`;`ctx:source_nest_ctx`;`source_posGroupStack ctx prog us ds(grp:(kname#kexpr)list)`;`hi:num`;
   `us:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`;`n:kname`;`source_lfpMember D n`;`ni:num`;`cty:kexpr`;
   `source_nestFrameMates ctx n`;`cs:(constant_val#num)list`;`rel:(num->V)->(num->V)->bool`]SOURCE_POS_GROUP_CTORS_FIT_MONO) THEN
  ASM_REWRITE_TAC[]);;
let source_positivity_instantiated_frame_fit_theorems=[
 "SOURCE_POS_INST_FRAME_ORIGIN",SOURCE_POS_INST_FRAME_ORIGIN;
 "SOURCE_POS_INST_FRAME_FIT_MONO",SOURCE_POS_INST_FRAME_FIT_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTANTIATED FRAME FIT VERIFIED] %s\n%!" name)source_positivity_instantiated_frame_fit_theorems;;
