(* Exact selected normalized constructor rows retain the accepted return
   guard, without replacing field or result tables. *)
open Con_leche;;
open Source_recursive_result_records;;
open Source_accepted_recursive_results;;
let SOURCE_RECORDED_RESULTS_CLOSED = prove
 (`!ctx p outs m j fs. source_ctxNames ctx=source_memberNames p /\ m<LENGTH(source_ctxNames ctx) /\
   ALL2(ALL2(source_resultRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)))
     (MAP source_ms_ctors(source_bs_members p))outs /\ source_nthOption(source_recordedFields ctx p outs m)j=SOME fs ==>
   ALL(source_noHoles(source_afterHoles(source_closedHoles(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0))fs))
     (source_getDefault(source_recordedResults ctx p outs m)j[])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL2(source_resultRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0))
    (source_ms_ctors(source_blockMemberAt p m))(source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[])` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTOR_RELATION_AT THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`source_ms_ctors(source_blockMemberAt p m)`;`source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[]`;
    `source_hiAt ctx 0`;`source_ctxNumParams ctx`;`source_hiAt ctx 0`;`j:num`;`fs:kexpr list`]SOURCE_RESULT_ROW_AT) THEN
  REWRITE_TAC[SOURCE_RECORDED_RESULTS;SOURCE_BOUNDED_CTOR_RESULTS;EQT_INTRO(ASSUME `m<LENGTH(source_ctxNames ctx)`)] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    UNDISCH_TAC `source_nthOption(source_recordedFields ctx p outs m)j=SOME fs` THEN
    REWRITE_TAC[SOURCE_RECORDED_FIELDS;SOURCE_BOUNDED_CTOR_FIELDS;EQT_INTRO(ASSUME `m<LENGTH(source_ctxNames ctx)`);SOURCE_HI_AT;ADD_CLAUSES];
    REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES]]);;
let SOURCE_ACCEPTED_RECURSIVE_RESULT_AT = prove
 (`!ds r pins base p isRec out cvs p1 ctx hs cr css sorts mode outs st m j fs.
   source_checkFullFold r pins source_fullEmpty ds=INR base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p1 outs m)j=SOME fs ==>
   ALL(source_noHoles(source_afterHoles(\i. i<LENGTH(source_ctxNames ctx))fs))
    (source_getDefault(source_recordedResults ctx p1 outs m)j[])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`p1:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;
    `m:num`;`j:num`;`fs:kexpr list`] SOURCE_RECORDED_RESULTS_CLOSED) THEN
  REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;SOURCE_CLOSED_HOLES_PREFIX] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY];
    MATCH_MP_TAC SOURCE_ACCEPTED_RECURSIVE_RESULT_RECORDS THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`r:source_calls`;`pins:nat_pin_set list`;`base:source_full_env`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`hs:kexpr list`;`cr:source_calls`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`st:source_nest_state`] THEN
    ASM_REWRITE_TAC[]]);;
let source_recursive_result_table_theorems = [
 "SOURCE_RECORDED_RESULTS_CLOSED",SOURCE_RECORDED_RESULTS_CLOSED;
 "SOURCE_ACCEPTED_RECURSIVE_RESULT_AT",SOURCE_ACCEPTED_RECURSIVE_RESULT_AT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE RESULT TABLE VERIFIED] %s\n%!" name)source_recursive_result_table_theorems;;
