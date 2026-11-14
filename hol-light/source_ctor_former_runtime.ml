(* The actual accepted constructor fold retains the exact former head,
   with the same stored family and declared universe instantiation. *)
open Con_leche;;
open Source_ctor_former_heads;;
let SOURCE_ACCEPTED_INSTALLED_FORMER_HEAD = prove
 (`!S cval env r p isRec out cvs p1 ctx hs cr css sorts iws outs m cv phi us.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nthOption cvs m=SOME cv ==>
   source_projectionHead S
    (source_recordedCtorReadings S cval env(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out ctx iws p1 outs)
    (source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out)phi(cv_name cv)us=
   source_namedFormer S cval env ctx cv iws(source_recordedFields ctx p1 outs)(source_recordedResults ctx p1 outs)m
    (Level_substFn phi(cv_lparams cv)us)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_formersFresh out(MAP FST(source_allCtors p1))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_CTOR_LIST_FRESH THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;
      `cr:source_calls`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find out(cv_name cv)=SOME(CIIndAll cv(source_blockCapsAt p1 m isRec))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`p:source_block_shape`;`isRec:bool`;
      `out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `iws:(kname->num)->num->num`;`source_recordedFields ctx p1 outs`;`source_recordedResults ctx p1 outs`;`m:num`;`cv:constant_val`]
      SOURCE_ACCEPTED_FORMER_VALUE) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`source_recordedFormerReadings S cval env ctx iws p1 outs cvs`;
    `out:kenv`;`ctx:source_nest_ctx`;`iws:(kname->num)->num->num`;`p1:source_block_shape`;
    `outs:((source_nest_kind list#kexpr)list)list`;`cv_name cv`;`CIIndAll cv(source_blockCapsAt p1 m isRec)`;
    `phi:kname->num`;`us:klevel list`]SOURCE_CTOR_RETAINED_HEAD) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SOURCE_RECORDED_FORMER_HEAD THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`hs:kexpr list`] THEN ASM_REWRITE_TAC[]);;
let source_ctor_former_runtime_theorems=["SOURCE_ACCEPTED_INSTALLED_FORMER_HEAD",SOURCE_ACCEPTED_INSTALLED_FORMER_HEAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR FORMER RUNTIME VERIFIED] %s\n%!" name)source_ctor_former_runtime_theorems;;
