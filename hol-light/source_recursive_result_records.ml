(* The executed constructor and root loops retain hole-free result indices
   at their exact paired field/result positions, for every field kind. *)
open Con_leche;;
open Source_constructor_semantic_rows;;
open Source_recorded_operator_bounds;;
open Source_recursive_result_syntax;;
let SOURCE_RESULT_RECORD_CLOSED = new_definition
 `source_resultRecordClosed d lo hi(c:constant_val#num)(q:source_nest_kind list#kexpr) <=>
   ALL(source_noHoles(source_afterHoles(source_closedHoles d lo hi)(source_readCtorFields d(SND c)(SND q))))
     (source_readCtorResults d(SND c)(SND q))`;;
let SOURCE_NEST_CTORS_RESULTS = prove
 (`!cs ctx r env fuel prog hi us ds names holes st outs st'.
   source_whnfFrames r env /\ hi=source_hiAt ctx(LENGTH prog) /\
   (!c crest. MEM c cs /\
     source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams(FST c))us(cv_type(FST c)))=SOME crest ==>
     source_frame hi crest) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes cs st=INR(outs,st') ==>
   ALL2(source_resultRecordClosed hi(source_ctxNumParams ctx)hi)cs outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO_MEMBER THEN
  EXISTS_TAC `\c:constant_val#num. \q:source_nest_kind list#kexpr. ?rest s qs s'.
    source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS c rest)s=INR(CONS q qs,s')` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_CTORS_CALLS THEN MAP_EVERY EXISTS_TAC[`st:source_nest_state`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC[`c:constant_val#num`;`q:source_nest_kind list#kexpr`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `rest:(constant_val#num)list`
      (X_CHOOSE_THEN `s:source_nest_state`(X_CHOOSE_THEN `qs:(source_nest_kind list#kexpr)list`
        (X_CHOOSE_THEN `s':source_nest_state` ASSUME_TAC))))) THEN
    REWRITE_TAC[SOURCE_RESULT_RECORD_CLOSED] THEN
    MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:kexpr->num`;`prog:source_nest_hole list`;
      `hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
      `FST(c:constant_val#num)`;`SND(c:constant_val#num)`;`rest:(constant_val#num)list`;`s:source_nest_state`;
      `FST(q:source_nest_kind list#kexpr)`;`SND(q:source_nest_kind list#kexpr)`;`qs:(source_nest_kind list#kexpr)list`;
      `s':source_nest_state`]SOURCE_ACCEPTED_RECURSIVE_RESULTS) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;
let SOURCE_NEST_ROOT_RESULTS = prove
 (`!css r env ctx holes st outs st'. source_whnfFrames r env /\
   (!cs c crest. MEM cs css /\ MEM c cs /\
     source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)holes
      (source_instantiateLevels(cv_lparams(FST c))(MAP LParam(source_ctxLps ctx))(cv_type(FST c)))=SOME crest ==>
     source_frame(source_hiAt ctx 0)crest) /\
   source_nestRoot r env ctx holes css st=INR(outs,st') ==>
   ALL2(ALL2(source_resultRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO_MEMBER THEN
  EXISTS_TAC `\cs:(constant_val#num)list. \os:(source_nest_kind list#kexpr)list. ?s s'.
    source_nestCtors ctx r env(\crest. source_nestPos r env ctx(source_whnfWalkFuel crest))[]
      (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs s=INR(os,s')` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_ROOT_CALLS THEN MAP_EVERY EXISTS_TAC[`st:source_nest_state`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC[`cs:(constant_val#num)list`;`os:(source_nest_kind list#kexpr)list`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `s:source_nest_state`(X_CHOOSE_THEN `s':source_nest_state` ASSUME_TAC))) THEN
    MATCH_MP_TAC SOURCE_NEST_CTORS_RESULTS THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`source_whnfWalkFuel`;`[]:source_nest_hole list`;
      `MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`source_ctxNames ctx`;`holes:kexpr list`;
      `s:source_nest_state`;`s':source_nest_state`] THEN
    ASM_REWRITE_TAC[LENGTH] THEN ASM_MESON_TAC[]]);;
let SOURCE_CTOR_READINGS_RESULTS = prove
 (`!cs outs d lo hi. ALL2(source_resultRecordClosed d lo hi)cs outs ==>
   ALL(\q:kexpr list#kexpr list. ALL(source_noHoles(source_afterHoles(source_closedHoles d lo hi)(FST q)))(SND q))
     (source_ctorReadings d cs outs)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `outs:(source_nest_kind list#kexpr)list`(cases "list")) THEN
  REWRITE_TAC[ALL2;SOURCE_CTOR_READINGS;SOURCE_ZIP;MAP;ALL;FST;SND;SOURCE_RESULT_RECORD_CLOSED] THEN
  ASM_MESON_TAC[SOURCE_CTOR_READINGS]);;
let SOURCE_RESULT_ROW_AT = prove
 (`!cs outs d lo hi j fs. ALL2(source_resultRecordClosed d lo hi)cs outs /\
   source_nthOption(source_ctorFields d cs outs)j=SOME fs ==>
   ALL(source_noHoles(source_afterHoles(source_closedHoles d lo hi)fs))(source_getDefault(source_ctorResults d cs outs)j[])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\q:kexpr list#kexpr list. ALL(source_noHoles(source_afterHoles(source_closedHoles d lo hi)(FST q)))(SND q))
    (source_ctorReadings d cs outs)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTOR_READINGS_RESULTS THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_nthOption(source_ctorFields d cs outs)j=SOME fs` THEN
  REWRITE_TAC[SOURCE_CTOR_FIELDS;SOURCE_NTH_OPTION_RUN;LENGTH_MAP] THEN STRIP_TAC THEN
  UNDISCH_TAC `ALL(\q:kexpr list#kexpr list. ALL(source_noHoles(source_afterHoles(source_closedHoles d lo hi)(FST q)))(SND q))
    (source_ctorReadings d cs outs)` THEN REWRITE_TAC[GSYM ALL_EL] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `EL j(MAP FST(source_ctorReadings d cs outs))=fs:kexpr list` THEN
  ASM_SIMP_TAC[EL_MAP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[SOURCE_CTOR_RESULTS;SOURCE_GET_DEFAULT;LENGTH_MAP;EL_MAP]);;
let source_recursive_result_records_theorems = [
 "SOURCE_NEST_CTORS_RESULTS",SOURCE_NEST_CTORS_RESULTS;
 "SOURCE_NEST_ROOT_RESULTS",SOURCE_NEST_ROOT_RESULTS;
 "SOURCE_CTOR_READINGS_RESULTS",SOURCE_CTOR_READINGS_RESULTS;
 "SOURCE_RESULT_ROW_AT",SOURCE_RESULT_ROW_AT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE RESULT RECORDS VERIFIED] %s\n%!" name)source_recursive_result_records_theorems;;
