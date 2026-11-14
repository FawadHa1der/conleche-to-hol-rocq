(* Actual former installation preserves prior stored records and covers
   every new visible member with the exact newly constructed datum. *)
open Con_leche;;
open Source_stored_lfp_state;;
open Source_recorded_lfp_former;;
open Source_recorded_lfp_parameters;;
open Source_recorded_former_context;;
let SOURCE_RECORDED_LFP_FORMER_RECORD = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws outs.
   SetTheory S /\ GradedEnvModel S env cval /\ (!phi. source_callsSound S cval env phi r) /\
   source_blockLevelParams p /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_lfpCore S(source_recordedLfpData S cval env ctx iws p1 outs) ==>
   source_lfpFormerRecord S(source_recordedLfpData S cval env ctx iws p1 outs)out
    (source_recordedFormerReadings S cval env ctx iws p1 outs cvs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;
    `ctx:source_nest_ctx`;`hs:kexpr list`;`iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`])
   [SOURCE_RECORDED_LFP_FORMER_SYNTAX;SOURCE_RECORDED_LFP_FORMER_VALUES;
    SOURCE_RECORDED_LFP_PARAMETER_COHERENCE;SOURCE_RECORDED_LFP_LEVEL_PARAMS;SOURCE_RECORDED_FORMERS_TRANSFER] THEN
  ASM_REWRITE_TAC[SOURCE_LFP_FORMER_RECORD] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`ctx:source_nest_ctx`;
   `iws:(kname->num)->num->num`;`p1:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`]
   SOURCE_RECORDED_LFP_RAW) THEN MESON_TAC[]);;
let SOURCE_RECORDED_LFP_OLD_RECORDS = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws outs blocks.
   SetTheory S /\ GradedEnvModel S env cval /\ (!phi. source_callsSound S cval env phi r) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ source_lfpFormerRecords S env cval blocks ==>
   source_lfpFormerRecords S out(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_LFP_FORMER_RECORDS_EXTEND THEN
  MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;
     `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;
     `ctx:source_nest_ctx`;`hs:kexpr list`;`iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`]
      SOURCE_RECORDED_FORMERS_TRANSFER) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN
    MATCH_MP_TAC SOURCE_ACCEPTED_FORMERS_OLD THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`p1:source_block_shape`] THEN
    ASM_REWRITE_TAC[]]);;
let SOURCE_RECORDED_LFP_FORMER_COVER = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws outs blocks.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ source_lfpFormerCover env blocks ==>
   source_lfpFormerCover out(APPEND blocks[source_recordedLfpData S cval env ctx iws p1 outs])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP cv_name cvs=source_ctxNames ctx` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_NAMES;SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  SUBGOAL_THEN `out=source_consBlockInds p1 isRec cvs 0 env` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_FORMER_COVER] THEN MAP_EVERY X_GEN_TAC[`n:kname`;`cv:constant_val`;`caps:ind_caps`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `MEM(n:kname)(source_ctxNames ctx)` THENL
   [UNDISCH_TAC `MEM(n:kname)(source_ctxNames ctx)` THEN GEN_REWRITE_TAC LAND_CONV[MEM_EXISTS_EL] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC[`source_recordedLfpData S cval env ctx iws p1 outs`;`m:num`] THEN
    ASM_REWRITE_TAC[MEM_APPEND;MEM;CONJUNCT1(SPEC_ALL SOURCE_RECORDED_LFP_RAW);SOURCE_NTH_OPTION_RUN];
    SUBGOAL_THEN `Env_find env n=SOME(CIIndAll cv caps)` ASSUME_TAC THENL
     [MP_TAC(SPECL[`cvs:constant_val list`;`p1:source_block_shape`;`isRec:bool`;`0`;`env:kenv`;`n:kname`]
       SOURCE_FORMERS_LOOKUP_OTHER) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
    UNDISCH_TAC `source_lfpFormerCover env blocks` THEN REWRITE_TAC[SOURCE_LFP_FORMER_COVER] THEN
    DISCH_THEN(MP_TAC o SPECL[`n:kname`;`cv:constant_val`;`caps:ind_caps`]) THEN
    ASM_REWRITE_TAC[MEM_APPEND;MEM] THEN MESON_TAC[]]);;
let SOURCE_RECORDED_LFP_FORMER_STATE = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws outs blocks.
   SetTheory S /\ GradedEnvModel S env cval /\ (!phi. source_callsSound S cval env phi r) /\
   source_blockLevelParams p /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_lfpCore S(source_recordedLfpData S cval env ctx iws p1 outs) /\ source_lfpFormerState S env cval blocks ==>
   source_lfpFormerState S out(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)
    (APPEND blocks[source_recordedLfpData S cval env ctx iws p1 outs])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_FORMER_STATE] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_FORMER_RECORDS_APPEND THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_RECORDED_LFP_OLD_RECORDS;
      MATCH_MP_TAC SOURCE_RECORDED_LFP_FORMER_RECORD] THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`hs:kexpr list`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_RECORDED_LFP_FORMER_COVER THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;`hs:kexpr list`] THEN
    ASM_REWRITE_TAC[]]);;
let source_recorded_lfp_state_theorems=[
 "SOURCE_RECORDED_LFP_FORMER_RECORD",SOURCE_RECORDED_LFP_FORMER_RECORD;
 "SOURCE_RECORDED_LFP_OLD_RECORDS",SOURCE_RECORDED_LFP_OLD_RECORDS;
 "SOURCE_RECORDED_LFP_FORMER_COVER",SOURCE_RECORDED_LFP_FORMER_COVER;
 "SOURCE_RECORDED_LFP_FORMER_STATE",SOURCE_RECORDED_LFP_FORMER_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED LFP STATE VERIFIED] %s\n%!" name)source_recorded_lfp_state_theorems;;
