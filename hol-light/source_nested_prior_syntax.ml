(* Fresh container annotations and constructor crests use only the prior
   signatures and the actual prior-supported parameter expressions. *)
open Con_leche;;
open Source_container_type_frames;;
open Source_resolution_crest;;
open Source_resolution_stored;;
open Source_table_ctor_presence;;
let SOURCE_NEST_INST_TYPE_RESOLVED = prove
 (`!ctx env prior hi key ni ty. source_storedResolved prior env /\ source_ctxFind ctx=Env_find env /\
   ALL(source_constsResolve prior)(source_keyArgs key) /\ source_nestInstType ctx hi key=INR(ni,ty) ==>
   source_constsResolve prior ty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_INST_TYPE] THEN
  REPEAT(source_identity_match_case_tac THEN
    ASM_REWRITE_TAC[SOURCE_UNWRAP;SOURCE_BIND_INL;SOURCE_FAIL;distinctness "sum"]) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;injectivity "sum";PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_INST_PIS_RESOLVES THEN
  MAP_EVERY EXISTS_TAC[`source_keyArgs key`;`source_instantiateLevels(cv_lparams a0)(source_keyLevels key)(cv_type a0)`] THEN
  ASM_REWRITE_TAC[SOURCE_RESOLVE_LEVELS] THEN
  MP_TAC(SPECL[`prior:kenv`;`env:kenv`;`source_keyName key`;`CIIndAll a0 a1`]SOURCE_STORED_RESOLVED_LOOKUP) THEN
  ASM_REWRITE_TAC[SOURCE_INFO_RESOLVED;toConstantVal] THEN ASM_MESON_TAC[]);;
let SOURCE_NEST_GROW_GROUP_RESOLVED = prove
 (`!names ctx env prior hi us ds grp out. source_storedResolved prior env /\ source_ctxFind ctx=Env_find env /\
   ALL(source_constsResolve prior)ds /\ ALL(\p. source_constsResolve prior(SND p))grp /\
   source_nestGrowGroup ctx hi us ds names grp=INR out ==> ALL(\p. source_constsResolve prior(SND p))out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_GROW_GROUP;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_GROW_GROUP;SOURCE_BIND_SUCCESS] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`env:kenv`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
    `APPEND(grp:(kname#kexpr)list)[(h:kname,SND(x:num#kexpr))]`] THEN
  ASM_REWRITE_TAC[ALL_APPEND;ALL;SND] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`prior:kenv`;`hi:num`;`SourceNestKey h us ds`;
    `FST(x:num#kexpr)`;`SND(x:num#kexpr)`]SOURCE_NEST_INST_TYPE_RESOLVED) THEN
  ASM_REWRITE_TAC[SOURCE_KEYARGS;PAIR]);;
let SOURCE_NEST_GROUP_HOLES_RESOLVED = prove
 (`!grp:(kname#kexpr)list. !prior hi. ALL(\p. source_constsResolve prior(SND p))grp ==>
   ALL(source_constsResolve prior)(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_MAP_IDX;ALL_MAP;o_DEF;SOURCE_CONSTS_RESOLVE] THEN
  MATCH_MP_TAC SOURCE_ALL_ZIP_RIGHT THEN ASM_REWRITE_TAC[]);;
let SOURCE_NEST_GROUP_CREST_RESOLVED = prove
 (`!prior env ctx hi us ds names n ni ty grp cv np nf crest.
   source_storedResolved prior env /\ source_ctxFind ctx=Env_find env /\ ALL(source_constsResolve prior)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   Env_find env(cv_name cv)=SOME(CICtor cv np nf) /\
   source_nestCrest(MAP FST grp)us ds(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)
    (source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest ==>
   source_constsResolve prior crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_constsResolve prior ty` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`prior:kenv`;`hi:num`;`SourceNestKey n us ds`;`ni:num`;`ty:kexpr`]
      SOURCE_NEST_INST_TYPE_RESOLVED) THEN ASM_REWRITE_TAC[SOURCE_KEYARGS];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\p:kname#kexpr. source_constsResolve prior(SND p))grp` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_GROW_GROUP_RESOLVED THEN
    MAP_EVERY EXISTS_TAC[`names:kname list`;`ctx:source_nest_ctx`;`env:kenv`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
      `[(n:kname,ty:kexpr)]`] THEN ASM_REWRITE_TAC[ALL;SND];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CREST_RESOLVES THEN MAP_EVERY EXISTS_TAC
   [`MAP FST(grp:(kname#kexpr)list)`;`us:klevel list`;`ds:kexpr list`;
    `source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp`;`source_instantiateLevels(cv_lparams cv)us(cv_type cv)`] THEN
  ASM_REWRITE_TAC[SOURCE_RESOLVE_LEVELS;ALL_APPEND] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`prior:kenv`;`env:kenv`;`cv_name cv`;`CICtor cv np nf`]SOURCE_STORED_RESOLVED_LOOKUP) THEN
    ASM_REWRITE_TAC[SOURCE_INFO_RESOLVED;toConstantVal] THEN MESON_TAC[];
    MATCH_MP_TAC SOURCE_NEST_GROUP_HOLES_RESOLVED THEN ASM_REWRITE_TAC[]]);;
let source_nested_prior_syntax_theorems=[
 "SOURCE_NEST_INST_TYPE_RESOLVED",SOURCE_NEST_INST_TYPE_RESOLVED;
 "SOURCE_NEST_GROW_GROUP_RESOLVED",SOURCE_NEST_GROW_GROUP_RESOLVED;
 "SOURCE_NEST_GROUP_HOLES_RESOLVED",SOURCE_NEST_GROUP_HOLES_RESOLVED;
 "SOURCE_NEST_GROUP_CREST_RESOLVED",SOURCE_NEST_GROUP_CREST_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED PRIOR SYNTAX VERIFIED] %s\n%!" name)source_nested_prior_syntax_theorems;;
