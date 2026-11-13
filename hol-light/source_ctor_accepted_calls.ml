(* Real accepted rows supply the raw checker call and declared universe list
   at the same position as the positivity record. *)
open Con_leche;;
open Source_ctor_position_metadata;;
let SOURCE_BLOCK_SORT_LEVEL_PARAMS = prove
 (`!p s. source_blockLevelParams(source_blockWithSort p s) <=> source_blockLevelParams p`,
  REWRITE_TAC[SOURCE_BLOCK_LEVEL_PARAMS;SOURCE_BLOCK_SORT_FIELDS;SOURCE_BLOCK_SORT_LEVELS]);;
let SOURCE_ACCEPTED_CTOR_LEVELS = prove
 (`!r env p isRec out cvs p1 ctx hs m j cv nf.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_blockLevelParams p /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ m<LENGTH(source_ctxNames ctx) /\
   source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME(cv,nf) ==>
   cv_lparams cv=source_ctxLps ctx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_blockLevelParams p1` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_SORT_LEVEL_PARAMS];ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxNames ctx=source_memberNames p1 /\ source_ctxLps ctx=source_blockLps p1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN;SOURCE_CTXNAMES;SOURCE_CTXLPS];ALL_TAC] THEN
  SUBGOAL_THEN `m<LENGTH(source_bs_members p1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_MEMBER_NAMES;LENGTH_MAP];ALL_TAC] THEN
  MP_TAC(SPECL[`p1:source_block_shape`;`source_blockMemberAt p1 m`;`(cv:constant_val,nf:num)`]SOURCE_BLOCK_LEVELS_CTOR) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[SOURCE_BLOCK_MEMBER_AT] THEN ASM_MESON_TAC[MEM_EL];
    ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL]]);;
let SOURCE_ACCEPTED_CTOR_CALL = prove
 (`!r env p isRec out cvs p1 ctx hs css sorts m j cv nf.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockLevelParams p /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors r out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME(cv,nf) ==>
   ?cvTa checked. MEM cvTa cvs /\ cv_lparams cv=source_ctxLps ctx /\
    source_findIndex(cv_name(source_ms_cvT(source_blockMemberAt p1 m)))(source_ctxNames ctx)=SOME m /\
    source_checkSumCtor r out out(cv_name(source_ms_cvT(source_blockMemberAt p1 m)))
     (source_ctxLps ctx)(source_ctxNumParams ctx)(LENGTH(source_contextIndices ctx m))
     (source_bs_resSort p1)(source_bs_isProp p1)(source_bs_large p1)cv nf cvTa=INR checked`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`m:num`]SOURCE_ACCEPTED_CTOR_POSITION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `cvTa:constant_val` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`source_zip(source_bs_members p1)(cvs:constant_val list)`;`r:source_calls`;`out:kenv`;`out:kenv`;`p1:source_block_shape`;
    `(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`;`source_blockMemberAt p1 m`;`cvTa:constant_val`;
    `cv:constant_val`;`nf:num`]SOURCE_BLOCK_CTOR_CHECK_ORIGIN) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `checked:constant_val#klevel list`) THEN
  MAP_EVERY EXISTS_TAC[`cvTa:constant_val`;`checked:constant_val#klevel list`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
    `p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]
    SOURCE_ACCEPTED_CTOR_LEVELS) THEN ASM_REWRITE_TAC[]);;
let source_ctor_accepted_calls_theorems=[
 "SOURCE_BLOCK_SORT_LEVEL_PARAMS",SOURCE_BLOCK_SORT_LEVEL_PARAMS;
 "SOURCE_ACCEPTED_CTOR_LEVELS",SOURCE_ACCEPTED_CTOR_LEVELS;
 "SOURCE_ACCEPTED_CTOR_CALL",SOURCE_ACCEPTED_CTOR_CALL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR ACCEPTED CALLS VERIFIED] %s\n%!" name)source_ctor_accepted_calls_theorems;;
