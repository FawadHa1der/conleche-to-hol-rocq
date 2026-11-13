(* The real positivity root retains each exact selected constructor call,
   including its tail and intermediate states. *)
open Con_leche;;
open Source_ctor_row_support;;
let SOURCE_RECORDED_CTOR_CALL = new_definition
 `source_recordedCtorCall r env ctx hs(c:constant_val#num)(q:source_nest_kind list#kexpr) <=>
   ?cs st os st'. source_nestCtors ctx r env(\crest. source_nestPos r env ctx(source_whnfWalkFuel crest))[]
    (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)hs(CONS c cs)st=
    INR(CONS q os,st')`;;
let SOURCE_ROOT_CTOR_CALLS = prove
 (`!css r env ctx hs st outs st'. source_nestRoot r env ctx hs css st=INR(outs,st') ==>
   ALL2(ALL2(source_recordedCtorCall r env ctx hs))css outs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO THEN
  EXISTS_TAC `\cs:(constant_val#num)list. \os:(source_nest_kind list#kexpr)list. ?s s'. source_nestCtors ctx r env
    (\crest. source_nestPos r env ctx(source_whnfWalkFuel crest))[]
    (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)hs cs s=INR(os,s')` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC[`cs:(constant_val#num)list`;`os:(source_nest_kind list#kexpr)list`] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:source_nest_state`(X_CHOOSE_THEN `s':source_nest_state` ASSUME_TAC)) THEN
    MP_TAC(SPECL[`cs:(constant_val#num)list`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
      `\crest. source_nestPos r env ctx(source_whnfWalkFuel crest)`;`[]:source_nest_hole list`;
      `source_hiAt ctx 0`;`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`source_ctxNames ctx`;`hs:kexpr list`;
      `s:source_nest_state`;`os:(source_nest_kind list#kexpr)list`;`s':source_nest_state`]SOURCE_NEST_CTORS_CALLS) THEN
    ASM_REWRITE_TAC[GSYM SOURCE_RECORDED_CTOR_CALL;ETA_AX];
    MATCH_MP_TAC SOURCE_NEST_ROOT_CALLS THEN MAP_EVERY EXISTS_TAC[`st:source_nest_state`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_ROOT_INDEXED_CTOR_CALL = prove
 (`!r env ctx hs css outs st st' p m j cv nf ks closed.
   source_nestRoot r env ctx hs css st=INR(outs,st') /\ css=MAP source_ms_ctors(source_bs_members p) /\
   source_ctxNames ctx=source_memberNames p /\ m<LENGTH(source_ctxNames ctx) /\
   source_nthOption(source_ms_ctors(source_blockMemberAt p m))j=SOME(cv,nf) /\
   source_nthOption(source_getDefault outs m[])j=SOME(ks,closed) ==>
   source_recordedCtorCall r env ctx hs(cv,nf)(ks,closed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RECORDED_PAIR_PROPERTY THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`p:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;`m:num`;`j:num`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`css:((constant_val#num)list)list`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `st:source_nest_state`;`outs:((source_nest_kind list#kexpr)list)list`;`st':source_nest_state`]SOURCE_ROOT_CTOR_CALLS) THEN ASM_REWRITE_TAC[]);;
let source_root_ctor_origins_theorems=[
 "SOURCE_ROOT_CTOR_CALLS",SOURCE_ROOT_CTOR_CALLS;
 "SOURCE_ROOT_INDEXED_CTOR_CALL",SOURCE_ROOT_INDEXED_CTOR_CALL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ROOT CTOR ORIGINS VERIFIED] %s\n%!" name)source_root_ctor_origins_theorems;;
