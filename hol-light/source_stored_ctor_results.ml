(* The stored result row is the exact canonical raw constructor return.
   This syntax companion is independent of all carrier semantic laws. *)
open Con_leche;;
open Source_stored_ctor_syntax_state;;
open Source_normal_crest_results;;
let SOURCE_LFP_CTOR_RESULT = new_definition
 `source_lfpCtorResult D m j cv nf <=> ?canon.
   source_nestCanonCrest(source_lfpNames D)(MAP LParam(source_lfpLparams D))(LENGTH(source_lfpParams D))
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=SOME canon /\
   source_getDefault(source_lfpResults D m)j[]=
    source_readCtorResults(LENGTH(source_lfpParams D)+source_lfpMembers D)nf canon`;;
let SOURCE_LFP_CTOR_RESULTS = new_definition
 `source_lfpCtorResults D env <=> !m j fs.
   m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs ==>
   ?cv nf. source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_lfpCtorResult D m j cv nf`;;
let SOURCE_LFP_CTOR_RESULTS_EXTEND = prove
 (`!D env next. source_lfpCtorResults D env /\
   (!n ci. Env_find env n=SOME ci ==> Env_find next n=SOME ci) ==>
   source_lfpCtorResults D next`,
  REWRITE_TAC[SOURCE_LFP_CTOR_RESULTS] THEN MESON_TAC[]);;
let SOURCE_LFP_CTOR_RESULTS_LOOKUP = prove
 (`!D env m j fs n cv np nf. source_lfpCtorResults D env /\ m<source_lfpMembers D /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\ source_nthOption(source_lfpCtorNames D m)j=SOME n /\
   Env_find env n=SOME(CICtor cv np nf) ==>
   cv_name cv=n /\ np=LENGTH(source_lfpParams D) /\ source_lfpCtorResult D m j cv nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `source_lfpCtorResults D env` THEN
  REWRITE_TAC[SOURCE_LFP_CTOR_RESULTS] THEN
  DISCH_THEN(MP_TAC o SPECL[`m:num`;`j:num`;`fs:kexpr list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `actual:constant_val`(X_CHOOSE_THEN `fields:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `cv_name actual=n` ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `actual:constant_val=cv /\ LENGTH(source_lfpParams D)=np /\ (fields:num)=nf` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `Env_find env(cv_name actual)=SOME(CICtor actual(LENGTH(source_lfpParams D))fields)` THEN
    ASM_REWRITE_TAC[injectivity "option";injectivity "constant_info"] THEN MESON_TAC[];
    ASM_MESON_TAC[]]);;
let SOURCE_LFP_CTOR_RESULT_CANONICAL = prove
 (`!D m j cv nf canon. source_lfpCtorResult D m j cv nf /\
   source_nestCanonCrest(source_lfpNames D)(MAP LParam(source_lfpLparams D))(LENGTH(source_lfpParams D))
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=SOME canon ==>
   source_getDefault(source_lfpResults D m)j[]=
    source_readCtorResults(LENGTH(source_lfpParams D)+source_lfpMembers D)nf canon`,
  REWRITE_TAC[SOURCE_LFP_CTOR_RESULT] THEN MESON_TAC[injectivity "option"]);;
let SOURCE_LFP_CTOR_RESULT_COVERAGE = new_definition
 `source_lfpCtorResultCoverage env blocks <=> !D. MEM D blocks ==> source_lfpCtorResults D env`;;
let SOURCE_LFP_CTOR_RESULT_COVERAGE_EMPTY = prove
 (`!env. source_lfpCtorResultCoverage env []`,
  REWRITE_TAC[SOURCE_LFP_CTOR_RESULT_COVERAGE;MEM]);;
let SOURCE_LFP_CTOR_RESULT_COVERAGE_EXTEND = prove
 (`!env next blocks. source_lfpCtorResultCoverage env blocks /\
   (!n ci. Env_find env n=SOME ci ==> Env_find next n=SOME ci) ==>
   source_lfpCtorResultCoverage next blocks`,
  REWRITE_TAC[SOURCE_LFP_CTOR_RESULT_COVERAGE] THEN MESON_TAC[SOURCE_LFP_CTOR_RESULTS_EXTEND]);;
let SOURCE_LFP_CTOR_RESULT_COVERAGE_APPEND = prove
 (`!env blocks D. source_lfpCtorResultCoverage env blocks /\ source_lfpCtorResults D env ==>
   source_lfpCtorResultCoverage env(APPEND blocks[D])`,
  REWRITE_TAC[SOURCE_LFP_CTOR_RESULT_COVERAGE;MEM_APPEND;MEM] THEN MESON_TAC[]);;
let source_stored_ctor_results_theorems=[
 "SOURCE_LFP_CTOR_RESULTS_EXTEND",SOURCE_LFP_CTOR_RESULTS_EXTEND;
 "SOURCE_LFP_CTOR_RESULTS_LOOKUP",SOURCE_LFP_CTOR_RESULTS_LOOKUP;
 "SOURCE_LFP_CTOR_RESULT_CANONICAL",SOURCE_LFP_CTOR_RESULT_CANONICAL;
 "SOURCE_LFP_CTOR_RESULT_COVERAGE_EMPTY",SOURCE_LFP_CTOR_RESULT_COVERAGE_EMPTY;
 "SOURCE_LFP_CTOR_RESULT_COVERAGE_EXTEND",SOURCE_LFP_CTOR_RESULT_COVERAGE_EXTEND;
 "SOURCE_LFP_CTOR_RESULT_COVERAGE_APPEND",SOURCE_LFP_CTOR_RESULT_COVERAGE_APPEND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CTOR RESULTS VERIFIED] %s\n%!" name)source_stored_ctor_results_theorems;;
