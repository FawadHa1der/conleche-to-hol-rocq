(* Counts come from the successful source constructor and positivity calls,
   not from a semantic model assumption or an added runtime check. *)
open Con_leche;;
open Source_ctor_telescope_counts;;
open Source_ctor_entry_outputs;;
open Source_ctor_accepted_calls;;
let SOURCE_RECORDED_CTOR_FIELD_COUNT = prove
 (`!r env ctx hs cv nf ks closed. source_recordedCtorCall r env ctx hs(cv,nf)(ks,closed) ==>
   LENGTH(source_readCtorFields(source_hiAt ctx 0)nf closed)=nf`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RECORDED_CTOR_CALL] THEN
  DISCH_THEN(X_CHOOSE_THEN `cs:(constant_val#num)list`(X_CHOOSE_THEN `st:source_nest_state`
    (X_CHOOSE_THEN `os:(source_nest_kind list#kexpr)list`(X_CHOOSE_THEN `st':source_nest_state` ASSUME_TAC)))) THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
    `\crest. source_nestPos r env ctx(source_whnfWalkFuel crest)`;`[]:source_nest_hole list`;`source_hiAt ctx 0`;
    `MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`source_ctxNames ctx`;`hs:kexpr list`;
    `cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;
    `os:(source_nest_kind list#kexpr)list`;`st':source_nest_state`]SOURCE_NEST_CTOR_HEAD_OUTPUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `nds:kexpr list`
    (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `next:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `LENGTH(nds:kexpr list)=nf` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_READ_CLOSED_CTOR_COUNT]);;
let SOURCE_CHECKED_CTOR_PARAMETER_COUNT = prove
 (`!r support env t lps np ni s prop large cv nf cvTa checked.
   source_checkSumCtor r support env t lps np ni s prop large cv nf cvTa=INR checked ==>
   LENGTH(source_formerParameters np cv)=np`,
  MESON_TAC[SOURCE_SUM_CTOR_PARAMETER_PARTS;SOURCE_CTOR_PARAMETER_COUNT]);;
let SOURCE_ACCEPTED_CTOR_ENTRY_COUNTS = prove
 (`!r env p isRec out cvs p1 ctx hs css sorts outs st cv m j nf closed.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockLevelParams p /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors r out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot r out ctx hs css source_emptyNestState=INR(outs,st) /\
   MEM(cv,m,j,nf,closed)(source_recordedCtorEntries p1 outs) ==>
   LENGTH(source_formerParameters(source_ctxNumParams ctx)cv)=source_ctxNumParams ctx /\
   LENGTH(source_readCtorFields(source_hiAt ctx 0)nf closed)=nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1) /\ source_ctxNames ctx=source_memberNames p1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CTOR_ROWS_EXACT;SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  SUBGOAL_THEN `ALL2(ALL2(source_recordedCtorCall r out ctx hs))(MAP source_ms_ctors(source_bs_members p1))outs` ASSUME_TAC THENL
   [MP_TAC(SPECL[`css:((constant_val#num)list)list`;`r:source_calls`;`out:kenv`;`ctx:source_nest_ctx`;`hs:kexpr list`;
     `source_emptyNestState`;`outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`]SOURCE_ROOT_CTOR_CALLS) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`p1:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;
    `source_recordedCtorCall r out ctx hs`;`cv:constant_val`;`m:num`;`j:num`;`nf:num`;`closed:kexpr`]SOURCE_CTOR_ENTRY_OUTPUT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ks:source_nest_kind list` STRIP_ASSUME_TAC))) THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
     `p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`css:((constant_val#num)list)list`;
     `sorts:((klevel list)list)list`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]SOURCE_ACCEPTED_CTOR_CALL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `cvTa:constant_val`(X_CHOOSE_THEN `checked:constant_val#klevel list` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL[`r:source_calls`;`out:kenv`;`out:kenv`;`cv_name(source_ms_cvT(source_blockMemberAt p1 m))`;
      `source_ctxLps ctx`;`source_ctxNumParams ctx`;`LENGTH(source_contextIndices ctx m)`;`source_bs_resSort p1`;
      `source_bs_isProp p1`;`source_bs_large p1`;`cv:constant_val`;`nf:num`;`cvTa:constant_val`;`checked:constant_val#klevel list`]
      SOURCE_CHECKED_CTOR_PARAMETER_COUNT) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_RECORDED_CTOR_FIELD_COUNT THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`out:kenv`;`hs:kexpr list`;`cv:constant_val`;`ks:source_nest_kind list`] THEN ASM_REWRITE_TAC[]]);;
let source_ctor_record_counts_theorems=[
 "SOURCE_RECORDED_CTOR_FIELD_COUNT",SOURCE_RECORDED_CTOR_FIELD_COUNT;
 "SOURCE_CHECKED_CTOR_PARAMETER_COUNT",SOURCE_CHECKED_CTOR_PARAMETER_COUNT;
 "SOURCE_ACCEPTED_CTOR_ENTRY_COUNTS",SOURCE_ACCEPTED_CTOR_ENTRY_COUNTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR RECORD COUNTS VERIFIED] %s\n%!" name)source_ctor_record_counts_theorems;;
