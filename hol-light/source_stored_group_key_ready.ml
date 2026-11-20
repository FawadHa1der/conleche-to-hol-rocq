(* Accepted root keys carry field accessibility for every later typed
   use. Actual group checking constructs this predicate for every member. *)
open Con_leche;;
open Source_stored_root_group_member;;
open Source_stored_group_selection;;
open Source_stored_key_pointfree;;
open Source_nested_variable_types;;
open Source_nested_telescope_context;;
let SOURCE_NESTED_KEY_READY = new_definition
 `source_nestedKeyReady S cval env phi ctx key <=>
   ALL(source_frame(source_hiAt ctx 0))(source_keyArgs key) /\
   (!current kb indices rel ni ty.
    source_nestedRelationFrame S ctx(Level_eval phi(source_ctxSort ctx))current(source_hiAt ctx 0+kb)rel /\
    source_nestedVariableTypes S cval env phi rel(source_hiAt ctx 0+kb)
     (mkAppN(EConst(source_keyName key)(source_keyLevels key))(APPEND(source_keyArgs key)indices)) /\
    source_nestInstType ctx(source_hiAt ctx(LENGTH(current:source_nest_hole list)))key=INR(ni,ty) /\
    LENGTH indices=ni /\
    ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH current))a)indices ==>
    source_nestedFieldConclusion S cval env phi ctx(Level_eval phi(source_ctxSort ctx))current(source_hiAt ctx 0+kb)
     (mkAppN(EConst(source_keyName key)(source_keyLevels key))(APPEND(source_keyArgs key)indices))
     (source_closedOccurrence ctx current(source_hiAt ctx 0+kb))rel)`;;
let SOURCE_LFP_ROOT_GROUP_KEYS_READY = prove
 (`!S D cval env us ds grp hi phi r ctx fuel prog st st' K n seed ni ty names blocks.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_whnfFrames r env /\
   GradedEnvModel S env cval /\ source_envScoped env /\ source_ctxNumParams ctx<=hi /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\
   source_lfpCtorReturnGuards D env /\ source_lfpCtorResults D env /\ source_lfpTableShape D /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH ds=LENGTH(source_lfpParams D) /\
   (!c. MEM c(MAP FST grp) <=> MEM c(source_lfpNames D)) /\ ALL(source_frame hi)ds /\
   source_keysAll K st /\ source_lfpFormerRecord S D env cval /\ source_ctxFind ctx=Env_find env /\
   hi=source_hiAt ctx 0 /\
   prog=REVERSE(source_groupNews us ds hi grp) /\
   source_nthOption(source_lfpNames D)seed=SOME n /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   source_lfpSupportedState S env cval blocks /\ MEM D blocks /\
   (!d rel' e before out. source_keysAll K before /\
     source_nestedRelationFrame S ctx(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))prog d rel' /\
     source_nestedVariableTypes S cval env phi rel' d e /\ source_nestPos r env ctx fuel prog d 0 e before=INR out ==>
     source_keysAll K(SND(SND out)) /\ source_nestedFieldConclusion S cval env phi ctx
      (source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))prog d(FST(SND out))
      (source_closedOccurrence ctx prog d)rel') /\ source_lfpFieldBounds S D /\
   source_nestFrame ctx r env(source_nestPos r env ctx fuel)[] hi us ds(LENGTH ds)grp st=INR st' ==>
   ALL(\p:kname#kexpr. source_nestedKeyReady S cval env phi ctx(SourceNestKey(FST p)us ds))grp`,

  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?cv caps. source_lfpFormerEntry D env seed n cv caps /\ cv_lparams cv=source_lfpLparams D`
   (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX;SOURCE_LFP_FORMER_ENTRY;SOURCE_LFP_LEVEL_PARAMS_LOOKUP];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us)=Level_eval phi(source_ctxSort ctx)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`seed:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
      `ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`ni:num`;`ty:kexpr`]SOURCE_LFP_KEY_INSTANCE_METADATA) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `p:kname#kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM(FST(p:kname#kexpr))(source_lfpNames D)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM_MAP];ALL_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`FST(p:kname#kexpr)`]SOURCE_LFP_MEMBER_SELECTED) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_NESTED_KEY_READY;SOURCE_KEYNAME;SOURCE_KEYLEVELS;SOURCE_KEYARGS] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`current:source_nest_hole list`;`kb:num`;`indices:kexpr list`;`rel0:(num->V)->(num->V)->bool`;
    `hni:num`;`hty:kexpr`] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;`env:kenv`;`us:klevel list`;`ds:kexpr list`;
    `grp:(kname#kexpr)list`;`hi:num`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;`fuel:num`;
    `prog:source_nest_hole list`;`st:source_nest_state`;`st':source_nest_state`;`current:source_nest_hole list`;
    `K:source_nest_key->bool`;`n:kname`;`seed:num`;`ni:num`;`ty:kexpr`;`names:kname list`;`indices:kexpr list`;
    `kb:num`;`rel0:(num->V)->(num->V)->bool`;`blocks:source_lfp_datum list`;`FST(p:kname#kexpr)`;
    `source_lfpMember D(FST(p:kname#kexpr))`;`hni:num`;`hty:kexpr`]SOURCE_LFP_ROOT_GROUP_MEMBER_SUPPORT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;
let SOURCE_NESTED_KEY_READY_USE = prove
 (`!S cval env phi ctx n us ds current kb indices rel ni ty.
   source_nestedKeyReady S cval env phi ctx(SourceNestKey n us ds) /\
   source_nestedRelationFrame S ctx(Level_eval phi(source_ctxSort ctx))current(source_hiAt ctx 0+kb)rel /\
   source_nestedVariableTypes S cval env phi rel(source_hiAt ctx 0+kb)(mkAppN(EConst n us)(APPEND ds indices)) /\
   source_nestInstType ctx(source_hiAt ctx(LENGTH(current:source_nest_hole list)))(SourceNestKey n us ds)=INR(ni,ty) /\
   LENGTH indices=ni /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH current))a)indices ==>
   source_nestedFieldConclusion S cval env phi ctx(Level_eval phi(source_ctxSort ctx))current(source_hiAt ctx 0+kb)
    (mkAppN(EConst n us)(APPEND ds indices))(source_closedOccurrence ctx current(source_hiAt ctx 0+kb))rel`,
  REWRITE_TAC[SOURCE_NESTED_KEY_READY;SOURCE_KEYNAME;SOURCE_KEYLEVELS;SOURCE_KEYARGS] THEN MESON_TAC[]);;
let source_stored_group_key_ready_theorems=[
 "SOURCE_LFP_ROOT_GROUP_KEYS_READY",SOURCE_LFP_ROOT_GROUP_KEYS_READY;
 "SOURCE_NESTED_KEY_READY_USE",SOURCE_NESTED_KEY_READY_USE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP KEY READY VERIFIED] %s\n%!" name)source_stored_group_key_ready_theorems;;
