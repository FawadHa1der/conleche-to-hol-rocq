(* Select the actual normalized return row at its stored paired position,
   then identify it with the canonical raw constructor return syntax. *)
open Con_leche;;
open Source_ctor_result_readings;;
open Source_normal_crest_results;;
open Source_recorded_domain_selection;;
open Source_recorded_row_exact;;
open Source_recorded_lfp_ctor_domains;;
open Source_stored_ctor_results;;
let SOURCE_RECORDED_CTOR_RESULT_READING = prove
 (`!ctx hs p outs m j fs.
   source_ctxNames ctx=source_memberNames p /\ m<LENGTH(source_ctxNames ctx) /\
   ALL2(ALL2(source_ctorResultReading(source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))
      (source_ctxParams ctx)(source_ctxNames ctx)hs))(MAP source_ms_ctors(source_bs_members p))outs /\
   source_nthOption(source_recordedFields ctx p outs m)j=SOME fs ==>
   ?c q. source_nthOption(source_ms_ctors(source_blockMemberAt p m))j=SOME c /\
    source_nthOption(source_getDefault outs m[])j=SOME q /\
    source_ctorResultReading(source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))
      (source_ctxParams ctx)(source_ctxNames ctx)hs c q /\
    source_getDefault(source_recordedResults ctx p outs m)j[]=source_readCtorResults(source_hiAt ctx 0)(SND c)(SND q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nthOption(source_ctorFields(source_hiAt ctx 0)
    (source_ms_ctors(source_blockMemberAt p m))(source_getDefault outs m[]))j=SOME fs` ASSUME_TAC THENL
   [UNDISCH_TAC `source_nthOption(source_recordedFields ctx p outs m)j=SOME fs` THEN
    REWRITE_TAC[SOURCE_RECORDED_FIELDS;SOURCE_BOUNDED_CTOR_FIELDS;
     EQT_INTRO(ASSUME `m<LENGTH(source_ctxNames ctx)`);SOURCE_HI_AT;ADD_CLAUSES];ALL_TAC] THEN
  MP_TAC(SPECL[`source_ms_ctors(source_blockMemberAt p m)`;`source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[]`;
    `source_hiAt ctx 0`;`j:num`;`fs:kexpr list`]SOURCE_CTOR_FIELDS_INVERSE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:constant_val#num`(X_CHOOSE_THEN `q:source_nest_kind list#kexpr` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`c:constant_val#num`;`q:source_nest_kind list#kexpr`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_ALL2_NTH THEN
    MAP_EVERY EXISTS_TAC[`source_ms_ctors(source_blockMemberAt p m)`;`source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[]`;
      `j:num`] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CTOR_RELATION_AT THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MP_TAC(SPECL[`source_ms_ctors(source_blockMemberAt p m)`;`source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[]`;
      `source_hiAt ctx 0`;`j:num`;`c:constant_val#num`;`q:source_nest_kind list#kexpr`]SOURCE_CTOR_ROWS_EXACT) THEN
    REWRITE_TAC[SOURCE_RECORDED_RESULTS;SOURCE_BOUNDED_CTOR_RESULTS;
      EQT_INTRO(ASSUME `m<LENGTH(source_ctxNames ctx)`);SOURCE_HI_AT;ADD_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;
let SOURCE_RECORDED_LFP_CTOR_RESULT = prove
 (`!S cval env ctx iws p outs hs m j fs.
   source_ctxNames ctx=source_memberNames p /\ m<LENGTH(source_ctxNames ctx) /\
   LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx /\
   LENGTH(source_lfpParams(source_recordedLfpData S cval env ctx iws p outs))=source_ctxNumParams ctx /\
   source_boundVariables(APPEND(source_ctxParams ctx)hs) /\
   ALL2(ALL2(source_ctorResultReading(source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))
      (source_ctxParams ctx)(source_ctxNames ctx)hs))(MAP source_ms_ctors(source_bs_members p))outs /\
   source_nthOption(source_recordedFields ctx p outs m)j=SOME fs ==>
   ?cv nf. source_nthOption(source_ms_ctors(source_blockMemberAt p m))j=SOME(cv,nf) /\
    source_lfpCtorResult(source_recordedLfpData S cval env ctx iws p outs)m j cv nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`hs:kexpr list`;`p:source_block_shape`;
    `outs:((source_nest_kind list#kexpr)list)list`;`m:num`;`j:num`;`fs:kexpr list`]SOURCE_RECORDED_CTOR_RESULT_READING) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:constant_val#num`(X_CHOOSE_THEN `q:source_nest_kind list#kexpr` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `source_ctorResultReading(source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))
      (source_ctxParams ctx)(source_ctxNames ctx)hs c q` THEN
  REWRITE_TAC[SOURCE_CTOR_RESULT_READING] THEN DISCH_THEN(X_CHOOSE_THEN `crest:kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?canon. source_nestCanonCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxNumParams ctx)
    (source_instantiateLevels(cv_lparams(FST(c:constant_val#num)))(MAP LParam(source_ctxLps ctx))(cv_type(FST c)))=SOME canon`
    (X_CHOOSE_THEN `canon:kexpr` ASSUME_TAC) THENL
   [UNDISCH_TAC `source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)hs
      (source_instantiateLevels(cv_lparams(FST(c:constant_val#num)))(MAP LParam(source_ctxLps ctx))(cv_type(FST c)))=SOME crest` THEN
    ASM_REWRITE_TAC[SOURCE_NEST_CREST;SOURCE_OPTION_MAP_SOME] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_readCtorResults(source_hiAt ctx 0)(SND(c:constant_val#num))crest=
    source_readCtorResults(source_hiAt ctx 0)(SND c)canon` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_ctxNames ctx`;`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`hs:kexpr list`;
      `source_instantiateLevels(cv_lparams(FST(c:constant_val#num)))(MAP LParam(source_ctxLps ctx))(cv_type(FST c))`;
      `crest:kexpr`;`canon:kexpr`;`source_hiAt ctx 0`;`SND(c:constant_val#num)`]SOURCE_BOUND_CREST_CANON_RESULTS) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`FST(c:constant_val#num)`;`SND(c:constant_val#num)`] THEN ASM_REWRITE_TAC[PAIR] THEN
  REWRITE_TAC[SOURCE_LFP_CTOR_RESULT] THEN
  EXISTS_TAC `canon:kexpr` THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_RAW;SOURCE_RECORDED_LFP_HEADER] THEN
  ASM_MESON_TAC[SOURCE_HI_AT;ADD_CLAUSES]);;
let source_recorded_ctor_result_reading_theorems=[
 "SOURCE_RECORDED_CTOR_RESULT_READING",SOURCE_RECORDED_CTOR_RESULT_READING;
 "SOURCE_RECORDED_LFP_CTOR_RESULT",SOURCE_RECORDED_LFP_CTOR_RESULT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED CTOR RESULT READING VERIFIED] %s\n%!" name)source_recorded_ctor_result_reading_theorems;;
