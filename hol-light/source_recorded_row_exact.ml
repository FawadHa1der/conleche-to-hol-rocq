(* Exact paired positions in the stored normalized constructor arrays. *)
open Con_leche;;
open Source_recorded_operator_bounds;;
let SOURCE_NTH_OPTION_ZIP = prove
 (`!xs:A list. !ys:B list. !j x y.
   source_nthOption xs j=SOME x /\ source_nthOption ys j=SOME y ==>
   source_nthOption(source_zip xs ys)j=SOME(x,y)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:B list`(cases "list")) THENL
   [REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];ALL_TAC] THEN
  STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THEN
  ASM_REWRITE_TAC[SOURCE_ZIP;SOURCE_NTH_OPTION_CONS;injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_GET_DEFAULT_NTH = prove
 (`!xs:A list. !j x d. source_nthOption xs j=SOME x ==> source_getDefault xs j d=x`,
  SIMP_TAC[SOURCE_NTH_OPTION_RUN;SOURCE_GET_DEFAULT]);;
let SOURCE_CTOR_ROWS_EXACT = prove
 (`!cs outs d j c q.
   source_nthOption cs j=SOME c /\ source_nthOption outs j=SOME q ==>
   source_nthOption(source_ctorFields d cs outs)j=SOME(source_readCtorFields d(SND(c:constant_val#num))(SND(q:source_nest_kind list#kexpr))) /\
   source_getDefault(source_ctorResults d cs outs)j[]=source_readCtorResults d(SND(c:constant_val#num))(SND(q:source_nest_kind list#kexpr))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nthOption(source_ctorReadings d cs outs)j=
    SOME(source_readCtorFields d(SND(c:constant_val#num))(SND(q:source_nest_kind list#kexpr)),source_readCtorResults d(SND(c:constant_val#num))(SND(q:source_nest_kind list#kexpr)))` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_CTOR_READINGS;SOURCE_NTH_OPTION_MAP] THEN
    SUBGOAL_THEN `source_nthOption(source_zip cs outs)j=SOME((c:constant_val#num),(q:source_nest_kind list#kexpr))` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_NTH_OPTION_ZIP THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[SOURCE_OPTION_MAP;FST;SND]];ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CTOR_FIELDS;SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP;FST];
    MATCH_MP_TAC SOURCE_GET_DEFAULT_NTH THEN
    ASM_REWRITE_TAC[SOURCE_CTOR_RESULTS;SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP;SND]]);;
let SOURCE_RECORDED_ROW_EXACT = prove
 (`!ctx p outs m j cv n ks closed fs body.
   m<LENGTH(source_ctxNames ctx) /\
   source_nthOption(source_ms_ctors(source_blockMemberAt p m))j=SOME(cv,n) /\
   source_nthOption(source_getDefault outs m[])j=SOME(ks,closed) /\ LENGTH fs=n /\
   source_readAt(source_hiAt ctx 0)closed=source_mkPis fs(source_readAt(source_hiAt ctx 0+n)body) ==>
   source_nthOption(source_recordedFields ctx p outs m)j=SOME fs /\
   source_getDefault(source_recordedResults ctx p outs m)j[]=MAP(source_readAt(source_hiAt ctx 0+n))(getAppArgs body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_ms_ctors(source_blockMemberAt p m)`;`source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[]`;`source_hiAt ctx 0`;
   `j:num`;`(cv:constant_val,n:num)`;`(ks:source_nest_kind list,closed:kexpr)`]SOURCE_CTOR_ROWS_EXACT) THEN
  ASM_REWRITE_TAC[FST;SND] THEN
  MP_TAC(SPECL[`source_hiAt ctx 0`;`n:num`;`closed:kexpr`;`fs:kexpr list`;
   `source_readAt(source_hiAt ctx 0+n)body`]SOURCE_READ_CTOR_EXACT) THEN
  ASM_REWRITE_TAC[SOURCE_READ_APP_ARGS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_FIELDS;SOURCE_RECORDED_RESULTS;SOURCE_BOUNDED_CTOR_FIELDS;SOURCE_BOUNDED_CTOR_RESULTS;
    SOURCE_HI_AT;ADD_CLAUSES]);;
let source_recorded_row_exact_theorems=[
 "SOURCE_NTH_OPTION_ZIP",SOURCE_NTH_OPTION_ZIP;
 "SOURCE_GET_DEFAULT_NTH",SOURCE_GET_DEFAULT_NTH;
 "SOURCE_CTOR_ROWS_EXACT",SOURCE_CTOR_ROWS_EXACT;
 "SOURCE_RECORDED_ROW_EXACT",SOURCE_RECORDED_ROW_EXACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECORDED ROW EXACT VERIFIED] %s\n%!" name)source_recorded_row_exact_theorems;;
