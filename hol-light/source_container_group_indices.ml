(* Every member of an actually expanded mutual group retains its own
   executed nestInstType check. Its exact N2 guard and source-frame bounds
   derive semantic index agreement for all reached members. *)
open Con_leche;;
open Source_container_index_agreement;;
open Source_container_type_frames;;
open Source_nest_frames;;
let SOURCE_NEST_GROW_GROUP_INSTANCES = prove
 (`!names ctx hi us ds grp out.
   (!p. MEM p grp ==> ?ni. source_nestInstType ctx hi(SourceNestKey(FST(p:kname#kexpr))us ds)=INR(ni,SND p)) /\
   source_nestGrowGroup ctx hi us ds names grp=INR out ==>
   !p. MEM p out ==> ?ni. source_nestInstType ctx hi(SourceNestKey(FST(p:kname#kexpr))us ds)=INR(ni,SND p)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_GROW_GROUP;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_GROW_GROUP;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `q:num#kexpr` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o SPECL[`ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
    `APPEND(grp:(kname#kexpr)list)[(h:kname,SND(q:num#kexpr))]`;`out:(kname#kexpr)list`]) THEN
  ASM_REWRITE_TAC[MEM_APPEND;MEM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[FST;SND] THEN
  ASM_MESON_TAC[PAIR]);;
let SOURCE_NEST_INDEX_FRAMED_AGREEMENT = prove
 (`!ctx env hi key ni ty d S cval phi rho rho'.
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   ALL(source_frame d)(source_keyArgs key) /\ source_nestInstType ctx hi key=INR(ni,ty) /\
   source_agreeOff(source_closedHoles d(source_ctxNumParams ctx)hi)rho rho' ==>
   source_teleEq S cval env phi rho rho'(source_readCtorFields d ni ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d ty` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_INST_TYPE_FRAME THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`env:kenv`;`hi:num`;`key:source_nest_key`;`ni:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_NEST_INDEX_AGREEMENT THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`hi:num`;`key:source_nest_key`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE]);;
let SOURCE_STORED_GROUP_INDEX_AGREEMENT = prove
 (`!ctx env hi n us ds ni ty names grp d S cval phi rho rho'.
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\ ALL(source_frame d)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   source_agreeOff(source_closedHoles d(source_ctxNumParams ctx)hi)rho rho' ==>
   !p. MEM p grp ==> ?nj.
    source_nestInstType ctx hi(SourceNestKey(FST(p:kname#kexpr))us ds)=INR(nj,SND p) /\
    nj=LENGTH(FST(source_piBinders(SND p))) /\
    source_teleEq S cval env phi rho rho'(source_readCtorFields d nj(SND p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!p. MEM p(grp:(kname#kexpr)list) ==>
    ?nj. source_nestInstType ctx hi(SourceNestKey(FST(p:kname#kexpr))us ds)=INR(nj,SND p)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_GROW_GROUP_INSTANCES THEN
    MAP_EVERY EXISTS_TAC[`names:kname list`;`[(n:kname,ty:kexpr)]`] THEN ASM_REWRITE_TAC[MEM] THEN X_GEN_TAC `entry:kname#kexpr` THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `ni:num` THEN ASM_REWRITE_TAC[FST;SND];ALL_TAC] THEN
  X_GEN_TAC `p:kname#kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?nj. source_nestInstType ctx hi(SourceNestKey(FST(p:kname#kexpr))us ds)=INR(nj,SND p)`
    (X_CHOOSE_TAC `nj:num`) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  EXISTS_TAC `nj:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_INST_TYPE_SORT];
    MATCH_MP_TAC SOURCE_NEST_INDEX_FRAMED_AGREEMENT THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`hi:num`;`SourceNestKey(FST(p:kname#kexpr))us ds`] THEN
    ASM_REWRITE_TAC[SOURCE_KEYARGS]]);;
let source_container_group_indices_theorems=[
 "SOURCE_NEST_GROW_GROUP_INSTANCES",SOURCE_NEST_GROW_GROUP_INSTANCES;
 "SOURCE_NEST_INDEX_FRAMED_AGREEMENT",SOURCE_NEST_INDEX_FRAMED_AGREEMENT;
 "SOURCE_STORED_GROUP_INDEX_AGREEMENT",SOURCE_STORED_GROUP_INDEX_AGREEMENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER GROUP INDICES VERIFIED] %s\n%!" name)source_container_group_indices_theorems;;
