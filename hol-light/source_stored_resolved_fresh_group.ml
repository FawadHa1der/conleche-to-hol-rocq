(* Actual group traversal with prior-supported field callbacks and
   only the selected existing stored core. *)
open Con_leche;;
open Source_stored_fresh_recorded_row;;
open Source_constructor_key_support;;
open Source_group_stored_selection;;
open Source_stored_group_row_coverage;;
open Source_stored_resolved_fresh_row;;
open Source_stored_local_key_finite;;
open Source_stored_local_indices;;
open Source_nested_prior_syntax;;
let SOURCE_LFP_RESOLVED_FRESH_GROUP = prove
 (`!S D cval env us ds grp hi phi r ctx fuel prog st outs st' k q rel outer K n seed ni ty names indices kb rel0 cs prior.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_storedResolved prior env /\ source_resolutionCalls prior env r /\ ALL(source_constsResolve prior)ds /\ source_whnfFrames r env /\
   GradedEnvModel S env cval /\ source_envScoped env /\ source_ctxNumParams ctx<=hi /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\
   source_lfpCtorReturnGuards D env /\ source_lfpCtorResults D env /\ source_lfpTableShape D /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH ds=LENGTH(source_lfpParams D) /\
   (!c. MEM c(MAP FST grp) <=> MEM c(source_lfpNames D)) /\ ALL(source_frame hi)ds /\
   source_hiAt ctx(LENGTH(prog:source_nest_hole list))=hi+LENGTH(grp:(kname#kexpr)list) /\
   source_ctxNumParams ctx+k=hi+LENGTH(grp:(kname#kexpr)list) /\ LENGTH(grp:(kname#kexpr)list)<=k /\
   source_keysAll K st /\ source_lfpFormerRecord S D env cval /\ source_ctxFind ctx=Env_find env /\
   hi=source_hiAt ctx(LENGTH(outer:source_nest_hole list)) /\
   prog=APPEND(REVERSE(source_groupNews us ds hi grp))outer /\ q=source_closedOccurrence ctx outer hi /\
   source_nestedRelationFrame S ctx(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))outer hi rel /\
   source_nthOption(source_lfpNames D)seed=SOME n /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   source_nestedVariableTypes S cval env phi rel0(hi+kb)(mkAppN(EConst n us)(APPEND ds indices)) /\
   rel=source_dropRel kb rel0 /\
   (!d rel' e before out. source_keysAll K before /\ source_constsResolve prior e /\
     source_nestedRelationFrame S ctx(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))prog d rel' /\
     source_nestedVariableTypes S cval env phi rel' d e /\ source_nestPos r env ctx fuel prog d 0 e before=INR out ==>
     source_keysAll K(SND(SND out)) /\ source_nestedFieldConclusion S cval env phi ctx
      (source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))prog d(FST(SND out))
      (source_closedOccurrence ctx prog d)rel') /\ source_lfpFieldBounds S D /\
   source_nestGroupCtors ctx(LENGTH ds)(MAP FST grp)=INR cs /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx fuel)prog(hi+LENGTH grp)us ds(MAP FST grp)
    (source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)cs st=INR(outs,st') ==>
   source_keysAll K st' /\
   (!m j fs. m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs ==>
    ?B. (!rho. source_smallAt S(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(B rho)) /\
     source_parameterBound(source_ctxNumParams ctx)hi B /\
     source_lfpRowSupport S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds)
      grp q(\rho. rel rho rho)rel m j(\rho X. B rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `R = \m j. ?B. (!rho. source_smallAt S(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(B rho)) /\
     source_parameterBound(source_ctxNumParams ctx)hi B /\
     source_lfpRowSupport S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds)
      grp q(\rho. rel rho rho)rel m j(\rho X. B rho)` THEN
  ABBREV_TAC `C = \p:constant_val#num. !m j fs. m<source_lfpMembers D /\
    source_nthOption(source_lfpFields D m)j=SOME fs /\
    source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name(FST p)) /\
    Env_find env(cv_name(FST p))=SOME(CICtor(FST p)(LENGTH(source_lfpParams D))(SND p)) ==> R m j` THEN
  SUBGOAL_THEN
   `!cv nf crest ctyty u before out. MEM(cv,nf)cs /\ source_keysAll K before /\
    source_nameNodup(cv_lparams cv) /\
    source_nestCrest(MAP FST grp)us ds(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)
     (source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    source_call_infer r env(hi+LENGTH grp)crest=INR ctyty /\ source_ensureSort r env(hi+LENGTH grp)ctyty=INR u /\
    source_nestFields(source_nestPos r env ctx fuel)prog(hi+LENGTH grp)nf 0 crest before=INR out /\
    source_nestResHead(FST(SND(SND out))) /\
    ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(hi+LENGTH grp)a)(getAppArgs(FST(SND(SND out)))) /\
    (!i. i<nf /\ ~source_kindOrdinary(source_getDefault(FST out)i SourceOrdinary) ==>
      ~source_structUsedLater(source_closeTelescope(FST(SND out))(hi+LENGTH grp)(FST(SND(SND out))))0 i) ==>
    source_keysAll K(SND(SND(SND out))) /\ C(cv,nf)` (LABEL_TAC "constructor_support") THENL
   [MAP_EVERY X_GEN_TAC[`cv:constant_val`;`nf:num`;`crest:kexpr`;`ctyty:kexpr`;`u:klevel`;
      `before:source_nest_state`;`out:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!m j fs. m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs /\
      source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
      Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) ==>
      source_keysAll K(SND(SND(SND(out:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))) /\ R m j` (LABEL_TAC "row_support") THENL
     [MAP_EVERY X_GEN_TAC[`m:num`;`j:num`;`fs:kexpr list`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `source_constsResolve prior crest` ASSUME_TAC THENL
       [MP_TAC(SPECL[`prior:kenv`;`env:kenv`;`ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
          `names:kname list`;`n:kname`;`ni:num`;`ty:kexpr`;`grp:(kname#kexpr)list`;`cv:constant_val`;
          `LENGTH(source_lfpParams D)`;`nf:num`;`crest:kexpr`]SOURCE_NEST_GROUP_CREST_RESOLVED) THEN
        ASM_REWRITE_TAC[];ALL_TAC] THEN
      MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cv:constant_val`;`cval:kname->(kname->num)->V`;`env:kenv`;
        `us:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`;`hi:num`;`m:num`;`j:num`;`fs:kexpr list`;`nf:num`;`crest:kexpr`;
        `phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`before:source_nest_state`;
        `FST(out:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;`FST(SND(out:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
        `FST(SND(SND(out:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;`SND(SND(SND(out:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
        `k:num`;`q:num->num->bool`;`rel:(num->V)->(num->V)->bool`;`outer:source_nest_hole list`;
        `source_keysAll K`;`n:kname`;`seed:num`;`ni:num`;`ty:kexpr`;`names:kname list`;`indices:kexpr list`;`kb:num`;
        `rel0:(num->V)->(num->V)->bool`;`ctyty:kexpr`;`u:klevel`;`prior:kenv`]SOURCE_LFP_RESOLVED_FRESH_ROW) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[];EXPAND_TAC "R" THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`ctx:source_nest_ctx`;`MAP FST(grp:(kname#kexpr)list)`;
      `LENGTH(ds:kexpr list)`;`cs:(constant_val#num)list`;`cv:constant_val`;`nf:num`]SOURCE_LFP_GROUP_CTOR_SELECTED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `fs:kexpr list` STRIP_ASSUME_TAC))) THEN
    CONJ_TAC THENL
     [USE_THEN "row_support"(MP_TAC o SPECL[`source_lfpMember D name`;`j:num`;`fs:kexpr list`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[];MESON_TAC[]];
      EXPAND_TAC "C" THEN REWRITE_TAC[FST;SND] THEN
      MAP_EVERY X_GEN_TAC[`m':num`;`j':num`;`fs':kexpr list`] THEN STRIP_TAC THEN
      USE_THEN "row_support"(MP_TAC o SPECL[`m':num`;`j':num`;`fs':kexpr list`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[];MESON_TAC[]]];ALL_TAC] THEN
  MP_TAC(SPECL[`cs:(constant_val#num)list`;`K:source_nest_key->bool`;`C:(constant_val#num)->bool`;
    `ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`\crest:kexpr. source_nestPos r env ctx fuel`;`prog:source_nest_hole list`;
    `hi+LENGTH(grp:(kname#kexpr)list)`;`us:klevel list`;`ds:kexpr list`;`MAP FST(grp:(kname#kexpr)list)`;
    `source_mapIdx(\i p. EFVar(hi+i)(SND p))(grp:(kname#kexpr)list)`;`st:source_nest_state`;
    `(outs:(source_nest_kind list#kexpr)list,st':source_nest_state)`]SOURCE_NEST_CTORS_KEY_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`cv:constant_val`;`nf:num`;`crest:kexpr`;`ctyty:kexpr`;`u:klevel`;
      `before:source_nest_state`;`out:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))`] THEN STRIP_TAC THEN
    USE_THEN "constructor_support"(MP_TAC o SPECL[`cv:constant_val`;`nf:num`;`crest:kexpr`;`ctyty:kexpr`;`u:klevel`;
      `before:source_nest_state`;`out:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];ASM_REWRITE_TAC[]];
    REWRITE_TAC[SND] THEN STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`m:num`;`j:num`;`fs:kexpr list`] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`ctx:source_nest_ctx`;`MAP FST(grp:(kname#kexpr)list)`;
    `LENGTH(ds:kexpr list)`;`cs:(constant_val#num)list`;`m:num`;`j:num`;`fs:kexpr list`]SOURCE_LFP_GROUP_ROW_COVERAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(C:(constant_val#num)->bool)(cv:constant_val,nf:num)` MP_TAC THENL [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  EXPAND_TAC "C" THEN REWRITE_TAC[FST;SND] THEN DISCH_THEN(MP_TAC o SPECL[`m:num`;`j:num`;`fs:kexpr list`]) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "R" THEN ASM_REWRITE_TAC[]);;
let source_stored_resolved_fresh_group_theorems=["SOURCE_LFP_RESOLVED_FRESH_GROUP",SOURCE_LFP_RESOLVED_FRESH_GROUP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED RESOLVED FRESH GROUP VERIFIED] %s\n%!" name)source_stored_resolved_fresh_group_theorems;;
