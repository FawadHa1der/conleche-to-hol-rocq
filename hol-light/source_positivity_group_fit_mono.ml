(* Actual group traversal covers every stored constructor row. The
   constructor induction conclusion therefore preserves every full fit. *)
open Con_leche;;
open Source_positivity_ctor_fit_mono;;
open Source_positivity_monotone_constructors;;
open Source_stored_group_row_coverage;;
open Source_stored_lfp_shape;;
open Source_stored_lfp_state;;
open Source_stored_ctor_syntax;;
open Source_stored_ctor_results;;
open Source_stored_ctor_return_guards;;
open Source_stored_lfp_data;;
open Source_ctor_access;;
let SOURCE_POS_GROUP_CTORS_FIT_MONO = prove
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
   source_hiAt ctx(LENGTH prog)=hi+LENGTH grp /\
   source_posMonoContext S ctx prog(hi+LENGTH grp)(source_lfpGroupMonoRel S D(Level_substFn phi(source_lfpLparams D)us)grp(source_groupKeyFrame S cval env phi hi ds)rel) /\
   (!cv nf. MEM(cv,nf)cs ==> source_posCtorMono S cval env phi r ctx prog(hi+LENGTH grp)us ds(MAP FST grp)
    (source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)cv nf) ==>
   !rho rho' X Y m idx j xs. rel rho rho' /\ m<source_lfpWidth D /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho'))Y /\
   c_tupleLe(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X Y /\
   source_lfpFit S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X m idx j xs ==>
   source_lfpFit S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y m idx j xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `m<source_lfpMembers D /\ source_lfpFormerSyntax D env /\ source_nameNodup(source_lfpNames D)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_TABLE_SHAPE];ALL_TAC] THEN
  SUBGOAL_THEN `?fs. source_nthOption(source_lfpFields D m)j=SOME fs`
   (X_CHOOSE_TAC `fs:kexpr list`) THENL [ASM_MESON_TAC[SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`ctx:source_nest_ctx`;
   `MAP FST(grp:(kname#kexpr)list)`;`LENGTH(ds:kexpr list)`;`cs:(constant_val#num)list`;
   `m:num`;`j:num`;`fs:kexpr list`]SOURCE_LFP_GROUP_ROW_COVERAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv`
   STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`m:num`;`j:num`;`fs:kexpr list`;`cv_name cv`;
     `cv:constant_val`;`LENGTH(source_lfpParams D)`;`nf:num`]SOURCE_LFP_CTOR_SYNTAX_LOOKUP) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpCtorReturnGuard D m cv nf` ASSUME_TAC THENL
   [MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`m:num`;`j:num`;`fs:kexpr list`;`cv_name cv`;
     `cv:constant_val`;`LENGTH(source_lfpParams D)`;`nf:num`]SOURCE_LFP_CTOR_RETURN_GUARDS_LOOKUP) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpCtorResult D m j cv nf` ASSUME_TAC THENL
   [MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`m:num`;`j:num`;`fs:kexpr list`;`cv_name cv`;
     `cv:constant_val`;`LENGTH(source_lfpParams D)`;`nf:num`]SOURCE_LFP_CTOR_RESULTS_LOOKUP) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
   `phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`hi:num`;
   `us:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`;`n:kname`;`seed:num`;`ni:num`;`ty:kexpr`;
   `names:kname list`;`cv:constant_val`;`nf:num`;`m:num`;`j:num`;`fs:kexpr list`;
   `rel:(num->V)->(num->V)->bool`;`rho:num->V`;`rho':num->V`;`X:num->V`;`Y:num->V`;`idx:V`;`xs:V list`]
    SOURCE_POS_CTOR_FIT_MONO) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]);;
let source_positivity_group_fit_mono_theorems=["SOURCE_POS_GROUP_CTORS_FIT_MONO",SOURCE_POS_GROUP_CTORS_FIT_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY GROUP FIT MONO VERIFIED] %s\n%!" name)source_positivity_group_fit_mono_theorems;;

