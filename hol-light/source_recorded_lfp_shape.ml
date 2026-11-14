(* Successful source positivity retains one normalized field/result row
   for every raw constructor.  This construction covers recursive blocks
   and keeps the exact existing recorded tables. *)
open Con_leche;;
open Source_stored_lfp_shape;;
open Source_recorded_lfp_data;;
open Source_root_ctor_origins;;
open Source_ctor_accepted_calls;;
let SOURCE_CTOR_ROWS_LENGTH = prove
 (`!cs:(constant_val#num)list. !outs:(source_nest_kind list#kexpr)list. !P d.
   ALL2 P cs outs ==> LENGTH(source_ctorFields d cs outs)=LENGTH cs /\
    LENGTH(source_ctorResults d cs outs)=LENGTH cs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `outs:(source_nest_kind list#kexpr)list`(cases "list")) THEN
  REWRITE_TAC[ALL2;SOURCE_CTOR_FIELDS;SOURCE_CTOR_RESULTS;SOURCE_CTOR_READINGS;SOURCE_ZIP;MAP;LENGTH] THEN
  ASM_MESON_TAC[SOURCE_CTOR_FIELDS;SOURCE_CTOR_RESULTS;SOURCE_CTOR_READINGS]);;
let SOURCE_RECORDED_LFP_TABLE_SHAPE = prove
 (`!S cval env ctx iws p outs P.
   source_ctxNames ctx=source_memberNames p /\ source_nameNodup(source_ctxNames ctx) /\
   ALL2(ALL2 P)(MAP source_ms_ctors(source_bs_members p))outs ==>
   source_lfpTableShape(source_recordedLfpData S cval env ctx iws p outs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_LFP_TABLE_SHAPE;SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_NAMES;
    SOURCE_LFP_MEMBERS;SOURCE_LFP_FIELDS;SOURCE_LFP_RESULTS;SOURCE_LFP_CTORNAMES;LENGTH_MAP] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ALL2 P(source_ms_ctors(source_blockMemberAt p m))
    (source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[])` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTOR_RELATION_AT THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RECORDED_FIELDS;SOURCE_RECORDED_RESULTS;SOURCE_BOUNDED_CTOR_FIELDS;SOURCE_BOUNDED_CTOR_RESULTS] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CTOR_ROWS_LENGTH THEN EXISTS_TAC `P:constant_val#num->source_nest_kind list#kexpr->bool` THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_ACCEPTED_LFP_TABLE_SHAPE = prove
 (`!S cval env r p isRec out cvs p1 ctx hs css sorts outs st iws.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors r out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot r out ctx hs css source_emptyNestState=INR(outs,st) ==>
   source_lfpTableShape(source_recordedLfpData S cval env ctx iws p1 outs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNames ctx=source_memberNames p1 /\ source_ctxNames ctx=source_memberNames p /\
    css=MAP source_ms_ctors(source_bs_members p1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_NAMES;SOURCE_ACCEPTED_CONTEXT_LAYOUT;Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY;
      SOURCE_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_RECORDED_LFP_TABLE_SHAPE THEN
  EXISTS_TAC `source_recordedCtorCall r out ctx hs` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`css:((constant_val#num)list)list`;`r:source_calls`;`out:kenv`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `source_emptyNestState`;`outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`]SOURCE_ROOT_CTOR_CALLS) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_recorded_lfp_shape_theorems=[
 "SOURCE_CTOR_ROWS_LENGTH",SOURCE_CTOR_ROWS_LENGTH;
 "SOURCE_RECORDED_LFP_TABLE_SHAPE",SOURCE_RECORDED_LFP_TABLE_SHAPE;
 "SOURCE_ACCEPTED_LFP_TABLE_SHAPE",SOURCE_ACCEPTED_LFP_TABLE_SHAPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED LFP SHAPE VERIFIED] %s\n%!" name)source_recorded_lfp_shape_theorems;;
