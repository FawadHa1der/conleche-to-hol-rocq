(* Syntactic nonrecursion constructs stored accessibility with the empty
   support set.  The original normalized field and result tables stay fixed. *)
open Con_leche;;
open Source_recursive_result_reading;;
open Source_recorded_carrier_closed;;
open Source_recorded_lfp_core;;
let SOURCE_RECORDED_LFP_NO_HOLES_ACCESSIBLE = prove
 (`!S cval env ctx iws p outs phi params. SetTheory S /\ source_ctxNames ctx=source_memberNames p /\
   ALL2(ALL2(source_ctorRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)))
     (MAP source_ms_ctors(source_bs_members p))outs ==>
   source_lfpAccessible S(source_recordedLfpData S cval env ctx iws p outs)phi params`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_LFP_ACCESSIBLE;SOURCE_RECORDED_LFP_FRAME_BASE] THEN
  REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_LEVEL;SOURCE_LFP_SORT;SOURCE_LFP_WIDTH;
   SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV;SOURCE_LFP_INDEX_SPACE;SOURCE_LFP_INDEXLEVEL;
   SOURCE_LFP_INDICES;SOURCE_LFP_FIELDS;SOURCE_LFP_RESULTS] THEN
  EXISTS_TAC `st_empty S` THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_SMALL_AT;st_empty] THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_TRUTH_BOUND THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_NO_HOLES_FIT_ACC THEN EXISTS_TAC `\i. i<LENGTH(source_ctxNames ctx)` THEN
    ASM_REWRITE_TAC[SOURCE_CANDIDATE_FRAME_OFF] THEN
    MAP_EVERY X_GEN_TAC[`m:num`;`j:num`;`fs:kexpr list`] THEN STRIP_TAC THEN
    MP_TAC(SPECL[`ctx:source_nest_ctx`;`p:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;
      `m:num`;`j:num`;`fs:kexpr list`]SOURCE_RECORDED_FIELD_CLOSED) THEN
    ASM_REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;SOURCE_CLOSED_HOLES_PREFIX]]);;
let source_recorded_lfp_nonrecursive_theorems=[
 "SOURCE_RECORDED_LFP_NO_HOLES_ACCESSIBLE",SOURCE_RECORDED_LFP_NO_HOLES_ACCESSIBLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED LFP NONRECURSIVE VERIFIED] %s\n%!" name)source_recorded_lfp_nonrecursive_theorems;;
