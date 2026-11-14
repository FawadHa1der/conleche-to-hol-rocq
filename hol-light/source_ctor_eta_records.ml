(* Eta flags expose an actual singleton recorded constructor, its exact
   normalized telescope, and the zero-index shape checked by the source. *)
open Con_leche;;
open Source_ctor_eta_shape;;
open Source_ctor_record_counts;;
let SOURCE_CHECKED_ETA_CONTEXT = prove
 (`!r env p isRec out cvs p1 ctx hs m former.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ source_nthOption cvs m=SOME former /\
   caps_eta(source_blockCapsAt p1 m isRec) ==>
   m<LENGTH(source_ctxNames ctx) /\ source_contextIndices ctx m=[] /\
   caps_etaParams(source_blockCapsAt p1 m isRec)=source_ctxNumParams ctx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `m<LENGTH(source_ctxNames ctx)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_POSITION];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_contextIndices ctx m)=source_ms_nIdx(source_blockMemberAt p1 m) /\
    source_ctxNumParams ctx=source_bs_nP p1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CTOR_POSITION];ALL_TAC] THEN
  MP_TAC(SPECL[`p1:source_block_shape`;`m:num`;`isRec:bool`]SOURCE_BLOCK_ETA_LAYOUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LENGTH_EQ_NIL]);;
let SOURCE_RECORDED_ETA_OUTPUT = prove
 (`!r env ctx hs p outs m isRec.
   source_ctxNames ctx=source_memberNames p /\ m<LENGTH(source_ctxNames ctx) /\
   ALL2(ALL2(source_recordedCtorCall r env ctx hs))(MAP source_ms_ctors(source_bs_members p))outs /\
   caps_eta(source_blockCapsAt p m isRec) ==>
   ?cv nf ks closed. source_ms_ctors(source_blockMemberAt p m)=[cv,nf] /\
    source_getDefault outs m[]=[ks,closed] /\ source_recordedCtorCall r env ctx hs(cv,nf)(ks,closed) /\
    source_recordedFields ctx p outs m=[source_readCtorFields(source_hiAt ctx 0)nf closed] /\
    MEM(cv,m,0,nf,closed)(source_recordedCtorEntries p outs) /\
    LENGTH(source_readCtorFields(source_hiAt ctx 0)nf closed)=nf /\
    caps_etaCtor(source_blockCapsAt p m isRec)=cv_name cv /\ caps_etaFields(source_blockCapsAt p m isRec)=nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`p:source_block_shape`;`m:num`;`isRec:bool`]SOURCE_BLOCK_ETA_LAYOUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ALL2(source_recordedCtorCall r env ctx hs)(source_ms_ctors(source_blockMemberAt p m))
    (source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[])` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTOR_RELATION_AT THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?q:source_nest_kind list#kexpr. source_getDefault outs m[]=[q]` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL[`source_recordedCtorCall r env ctx hs`;`(cv:constant_val,nf:num)`;`source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[]`]SOURCE_ALL2_SINGLE_OUTPUT) THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`cv:constant_val`;`nf:num`;`FST(q:source_nest_kind list#kexpr)`;`SND(q:source_nest_kind list#kexpr)`] THEN
  ASM_REWRITE_TAC[PAIR] THEN
  SUBGOAL_THEN `source_recordedCtorCall r env ctx hs(cv,nf)q` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL2];ALL_TAC] THEN
  ASM_REWRITE_TAC[PAIR] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RECORDED_SINGLE_FIELDS THEN MAP_EVERY EXISTS_TAC[`cv:constant_val`;`FST(q:source_nest_kind list#kexpr)`] THEN ASM_REWRITE_TAC[PAIR];
    ASM_REWRITE_TAC[SOURCE_CTOR_ENTRIES_MEMBER;LENGTH;LT_0;EL;HD;FST;SND;SOURCE_GET_DEFAULT;SOURCE_NTH_OPTION_CONS] THEN
    ASM_MESON_TAC[SOURCE_BLOCK_MEMBER_NAMES;LENGTH_MAP];
    MATCH_MP_TAC SOURCE_RECORDED_CTOR_FIELD_COUNT THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`hs:kexpr list`;`cv:constant_val`;`FST(q:source_nest_kind list#kexpr)`] THEN ASM_REWRITE_TAC[PAIR]]);;
let SOURCE_ACCEPTED_ETA_RECORD = prove
 (`!r env p isRec out cvs p1 ctx hs css sorts outs st m former.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockLevelParams p /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors r out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot r out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_nthOption cvs m=SOME former /\ caps_eta(source_blockCapsAt p1 m isRec) ==>
   m<LENGTH(source_ctxNames ctx) /\ source_contextIndices ctx m=[] /\
   caps_etaParams(source_blockCapsAt p1 m isRec)=source_ctxNumParams ctx /\
   ?cv nf ks closed. source_ms_ctors(source_blockMemberAt p1 m)=[cv,nf] /\
    source_getDefault outs m[]=[ks,closed] /\
    source_recordedFields ctx p1 outs m=[source_readCtorFields(source_hiAt ctx 0)nf closed] /\
    MEM(cv,m,0,nf,closed)(source_recordedCtorEntries p1 outs) /\
    LENGTH(source_formerParameters(source_ctxNumParams ctx)cv)=source_ctxNumParams ctx /\
    LENGTH(source_readCtorFields(source_hiAt ctx 0)nf closed)=nf /\
    caps_etaCtor(source_blockCapsAt p1 m isRec)=cv_name cv /\ caps_etaFields(source_blockCapsAt p1 m isRec)=nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `m<LENGTH(source_ctxNames ctx) /\ source_contextIndices ctx m=[] /\
    caps_etaParams(source_blockCapsAt p1 m isRec)=source_ctxNumParams ctx` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECKED_ETA_CONTEXT];ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_ctxNames ctx=source_memberNames p1 /\ css=MAP source_ms_ctors(source_bs_members p1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT;SOURCE_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
  SUBGOAL_THEN `ALL2(ALL2(source_recordedCtorCall r out ctx hs))(MAP source_ms_ctors(source_bs_members p1))outs` ASSUME_TAC THENL
   [MP_TAC(SPECL[`css:((constant_val#num)list)list`;`r:source_calls`;`out:kenv`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `source_emptyNestState`;`outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`]SOURCE_ROOT_CTOR_CALLS) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`out:kenv`;`ctx:source_nest_ctx`;`hs:kexpr list`;`p1:source_block_shape`;
    `outs:((source_nest_kind list#kexpr)list)list`;`m:num`;`isRec:bool`]SOURCE_RECORDED_ETA_OUTPUT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num`(X_CHOOSE_THEN `ks:source_nest_kind list`
    (X_CHOOSE_THEN `closed:kexpr` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC[`cv:constant_val`;`nf:num`;`ks:source_nest_kind list`;`closed:kexpr`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_ACCEPTED_CTOR_ENTRY_COUNTS]);;
let source_ctor_eta_records_theorems=[
 "SOURCE_CHECKED_ETA_CONTEXT",SOURCE_CHECKED_ETA_CONTEXT;
 "SOURCE_RECORDED_ETA_OUTPUT",SOURCE_RECORDED_ETA_OUTPUT;
 "SOURCE_ACCEPTED_ETA_RECORD",SOURCE_ACCEPTED_ETA_RECORD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR ETA RECORDS VERIFIED] %s\n%!" name)source_ctor_eta_records_theorems;;
