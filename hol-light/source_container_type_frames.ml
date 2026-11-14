(* Actual stored container instantiation and mutual-group construction
   preserve the source frames needed by normalized constructor recording. *)
open Con_leche;;
open Source_rule_scope;;
open Source_crest_image_frames;;
let SOURCE_INST_PIS_FRAME = prove
 (`!args d e tail. ALL(source_frame d)args /\ source_frame d e /\ source_instPisWith args e=SOME tail ==>
   source_frame d tail`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_INST_PIS_WITH;injectivity "option"] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST_PIS_WITH;distinctness "option";ALL;SOURCE_FRAME_PI_PARTS] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`d:num`;`source_inst1 h 0 a1`;`tail:kexpr`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_REWRITE_TAC[]);;
let SOURCE_NEST_INST_TYPE_FRAME = prove
 (`!ctx env hi key ni ty d. source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   ALL(source_frame d)(source_keyArgs key) /\ source_nestInstType ctx hi key=INR(ni,ty) ==>
   source_frame d ty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_INST_TYPE] THEN
  REPEAT(source_identity_match_case_tac THEN
    ASM_REWRITE_TAC[SOURCE_UNWRAP;SOURCE_BIND_INL;SOURCE_FAIL;distinctness "sum"]) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;injectivity "sum";PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_INST_PIS_FRAME THEN
  MAP_EVERY EXISTS_TAC[`source_keyArgs key`;`source_instantiateLevels(cv_lparams a0)(source_keyLevels key)(cv_type a0)`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`env:kenv`;`source_keyName key`;`CIIndAll a0 a1`;`d:num`;`source_keyLevels key`]SOURCE_STORED_TYPE_FRAME) THEN
  ASM_REWRITE_TAC[toConstantVal] THEN ASM_MESON_TAC[]);;
let SOURCE_NEST_GROW_GROUP_FRAMES = prove
 (`!names ctx env hi us ds grp out d. source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   ALL(source_frame d)ds /\ ALL(\p. source_frame d(SND p))grp /\
   source_nestGrowGroup ctx hi us ds names grp=INR out ==> ALL(\p. source_frame d(SND p))out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_GROW_GROUP;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_GROW_GROUP;SOURCE_BIND_SUCCESS] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`env:kenv`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
    `APPEND(grp:(kname#kexpr)list)[(h:kname,SND(x:num#kexpr))]`] THEN
  ASM_REWRITE_TAC[ALL_APPEND;ALL;SND] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`hi:num`;`SourceNestKey h us ds`;
    `FST(x:num#kexpr)`;`SND(x:num#kexpr)`;`d:num`]SOURCE_NEST_INST_TYPE_FRAME) THEN
  ASM_REWRITE_TAC[SOURCE_KEYARGS;PAIR]);;
let SOURCE_NEST_ARGUMENT_FRAMES = prove
 (`!args dep hi np. ALL(source_frame dep)args /\
   ALL(\x. source_bvarBound x=0 /\ source_fvarRange x<=hi)(source_take np args) ==>
   ALL(source_frame hi)(source_take np args)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_frame dep)(source_take np args)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SOURCE_RULE_TAKE] THEN ASM_MESON_TAC[RULE_ALL_TAKE_DROP];ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_FRAME] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_FRAME;SOURCE_WSCOPED_RANGE_TIGHTEN]);;
let source_container_type_frames_theorems=[
 "SOURCE_INST_PIS_FRAME",SOURCE_INST_PIS_FRAME;
 "SOURCE_NEST_INST_TYPE_FRAME",SOURCE_NEST_INST_TYPE_FRAME;
 "SOURCE_NEST_GROW_GROUP_FRAMES",SOURCE_NEST_GROW_GROUP_FRAMES;
 "SOURCE_NEST_ARGUMENT_FRAMES",SOURCE_NEST_ARGUMENT_FRAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CONTAINER TYPE FRAMES VERIFIED] %s\n%!" name)source_container_type_frames_theorems;;
