(* Actual group traversal with prior-supported field callbacks and
   only the selected existing stored core. *)
open Con_leche;;
open Source_stored_parameter_frame_support;;
open Source_parameter_key_context;;
open Source_stored_root_key_finite;;
open Source_root_relation_drop;;
open Source_container_depth_lower;;
open Source_stored_key_validity;;
open Source_stored_key_guards;;
open Source_stored_group_index_agreement;;
open Source_nested_variable_types;;
open Source_nested_telescope_context;;
open Source_stored_resolved_parameter_frame;;
open Source_stored_local_key_finite;;
open Source_stored_local_indices;;
open Source_nested_prior_syntax;;
let SOURCE_LFP_RESOLVED_ROOT_MEMBER = prove
 (`!S D cval env us ds grp hi phi r ctx fuel prog st st' current K n seed ni ty names indices kb rel0 head member hni hty prior.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_storedResolved prior env /\ source_resolutionCalls prior env r /\ ALL(source_constsResolve prior)ds /\ source_whnfFrames r env /\
   GradedEnvModel S env cval /\ source_envScoped env /\ source_ctxNumParams ctx<=hi /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\
   source_lfpCtorReturnGuards D env /\ source_lfpCtorResults D env /\ source_lfpTableShape D /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH ds=LENGTH(source_lfpParams D) /\
   (!c. MEM c(MAP FST grp) <=> MEM c(source_lfpNames D)) /\ ALL(source_frame hi)ds /\
   source_keysAll K st /\ source_lfpFormerRecord S D env cval /\ source_ctxFind ctx=Env_find env /\
   hi=source_hiAt ctx 0 /\
   prog=REVERSE(source_groupNews us ds hi grp) /\
   source_nestedRelationFrame S ctx(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))current(hi+kb)rel0 /\
   source_nthOption(source_lfpNames D)seed=SOME n /\
   source_nthOption(source_lfpNames D)member=SOME head /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestInstType ctx(source_hiAt ctx(LENGTH(current:source_nest_hole list)))(SourceNestKey head us ds)=INR(hni,hty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   source_nestedVariableTypes S cval env phi rel0(hi+kb)(mkAppN(EConst head us)(APPEND ds indices)) /\
   LENGTH indices=hni /\ ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(current:source_nest_hole list)))a)indices /\
   (!d rel' e before out. source_keysAll K before /\ source_constsResolve prior e /\
     source_nestedRelationFrame S ctx(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))prog d rel' /\
     source_nestedVariableTypes S cval env phi rel' d e /\ source_nestPos r env ctx fuel prog d 0 e before=INR out ==>
     source_keysAll K(SND(SND out)) /\ source_nestedFieldConclusion S cval env phi ctx
      (source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))prog d(FST(SND out))
      (source_closedOccurrence ctx prog d)rel') /\ source_lfpFieldBounds S D /\
   source_nestFrame ctx r env(source_nestPos r env ctx fuel)[] hi us ds(LENGTH ds)grp st=INR st' ==>
   source_keysAll K st' /\
   source_nestedFieldConclusion S cval env phi ctx(Level_eval phi(source_ctxSort ctx))current(hi+kb)
    (mkAppN(EConst head us)(APPEND ds indices))(source_closedOccurrence ctx current(hi+kb))rel0`,

  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nestInstType ctx hi(SourceNestKey head us ds)=INR(hni,hty)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_INST_TYPE_LOWER THEN EXISTS_TAC `source_hiAt ctx(LENGTH(current:source_nest_hole list))` THEN
    ASM_REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES] THEN MESON_TAC[LE_ADD;ADD_ASSOC];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestedRelationFrame S ctx(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))[] hi(source_dropRel kb rel0)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`ctx:source_nest_ctx`;`source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us)`;
      `current:source_nest_hole list`;`kb:num`;`rel0:(num->V)->(num->V)->bool`]SOURCE_NESTED_RELATION_ROOT_DROP) THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpKeyContext S D env cval phi us ds hi(source_dropRel kb rel0)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`ctx:source_nest_ctx`;
      `member:num`;`head:kname`;`phi:kname->num`;`us:klevel list`;`ds:kexpr list`;`indices:kexpr list`;`hi:num`;`kb:num`;
      `hni:num`;`hty:kexpr`;`rel0:(num->V)->(num->V)->bool`]SOURCE_LFP_TYPED_KEY_CONTEXT) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[GEM_LEGACY];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;`env:kenv`;`us:klevel list`;
    `ds:kexpr list`;`grp:(kname#kexpr)list`;`hi:num`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;`fuel:num`;
    `prog:source_nest_hole list`;`st:source_nest_state`;`st':source_nest_state`;`source_closedOccurrence ctx [] hi`;
    `source_dropRel kb rel0`;`[]:source_nest_hole list`;`K:source_nest_key->bool`;`n:kname`;`seed:num`;
    `ni:num`;`ty:kexpr`;`names:kname list`;`prior:kenv`]
     SOURCE_LFP_RESOLVED_PARAMETER_FRAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH;APPEND_NIL];DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "row_support"))] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?cv caps. source_lfpFormerEntry D env member head cv caps /\ cv_lparams cv=source_lfpLparams D`
   (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX;SOURCE_LFP_FORMER_ENTRY;SOURCE_LFP_LEVEL_PARAMS_LOOKUP];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestedTypedOn S cval env phi rel0(hi+kb)(mkAppN(EConst head us)(APPEND ds indices))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NESTED_VARIABLE_TYPED];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constOn S cval env phi rel0)(MAP(source_readAt(hi+kb))(indices:kexpr list))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NESTED_INDEX_GUARD_CONSTANT THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`source_hiAt ctx(LENGTH(current:source_nest_hole list))`;`head:kname`;`us:klevel list`;`ds:kexpr list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NESTED_RELATION_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `source_agreesOff(source_dropRel kb rel0)(source_closedHoles hi(source_ctxNumParams ctx)hi)` ASSUME_TAC THENL
   [UNDISCH_TAC `source_nestedRelationFrame S ctx(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))[] hi(source_dropRel kb rel0)` THEN
    ASM_REWRITE_TAC[SOURCE_NESTED_RELATION_FRAME;LENGTH] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `!sigma sigma' a. source_dropRel kb rel0 sigma sigma' /\ a<source_lfpMembers D ==>
     source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds sigma)(source_groupKeyFrame S cval env phi hi ds sigma')(source_lfpIndices D a)` ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma':num->V`;`a:num`] THEN STRIP_TAC THEN
    MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;
      `D:source_lfp_datum`;`ctx:source_nest_ctx`;`hi:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;`ni:num`;`ty:kexpr`;
      `names:kname list`;`grp:(kname#kexpr)list`;`phi:kname->num`;`sigma:num->V`;`sigma':num->V`]SOURCE_LFP_LOCAL_GROUP_INDEX_DOMAINS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_AGREES_OFF];ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `a:num`) THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`member:num`;`head:kname`;
    `cv:constant_val`;`caps:ind_caps`;`phi:kname->num`;`us:klevel list`;`ds:kexpr list`;`indices:kexpr list`;
    `ctx:source_nest_ctx`;`current:source_nest_hole list`;`hi:num`;`kb:num`;`hni:num`;`hty:kexpr`;`grp:(kname#kexpr)list`;
    `rel0:(num->V)->(num->V)->bool`]SOURCE_LFP_ROOT_KEY_FINITE_CONCLUSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[GEM_LEGACY];ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC[`a:num`;`j:num`] THEN STRIP_TAC THEN
    USE_THEN "row_support"(MP_TAC o SPECL[`a:num`;`j:num`;`EL j(source_lfpFields D a)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
    SUBGOAL_THEN `source_keyValid kb rel0=(\sigma. source_dropRel kb rel0 sigma sigma)` SUBST1_TAC THENL
     [MATCH_MP_TAC SOURCE_KEY_VALID_SELF THEN ASM_MESON_TAC[SOURCE_NESTED_RELATION_FRAME];ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[]]);;
let source_stored_resolved_root_member_theorems=["SOURCE_LFP_RESOLVED_ROOT_MEMBER",SOURCE_LFP_RESOLVED_ROOT_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED RESOLVED ROOT MEMBER VERIFIED] %s\n%!" name)source_stored_resolved_root_member_theorems;;
