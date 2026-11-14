(* An actual arbitrary-parameter instPisWith and original field opening
   fit exactly the source constructor's raw fields at the evaluated
   parameter values. No semantic Pi inversion or annotation-frame premise. *)
open Con_leche;;
open Source_field_parameter_syntax;;
open Source_open_field_reading_bounds;;
open Source_crest_parameters;;
let SOURCE_CLOSED_FIELDS_ZERO_RANGE = prove
 (`!fs k d j. source_rawTelescopeBounds 0 k fs ==> source_closedFields d j fs=fs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_RAW_TELESCOPE_BOUNDS;SOURCE_CLOSED_FIELDS;LE] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_CLOSE_NO_FVARS] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `SUC k` THEN ASM_REWRITE_TAC[]);;
let SOURCE_SPECIALIZED_DECLARED_FIELD_FIT = prove
 (`!args cty ps raw fs body declared nf d fvs result S cval env phi rho xs.
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   source_stripPis(LENGTH args)cty=SOME(ps,raw) /\ source_stripPis nf raw=SOME(fs,body) /\
   source_instPisWith args cty=SOME declared /\ source_openPisAtFvars nf declared d=SOME(fvs,result) ==>
   (source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))xs <=>
    source_spineFit S cval env phi
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)rho)fs xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`LENGTH(args:kexpr list)`;`cty:kexpr`;`ps:kexpr list`;`raw:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  MP_TAC(SPECL[`nf:num`;`raw:kexpr`;`fs:kexpr list`;`body:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `source_mkPis ps(source_mkPis fs body)=cty` ASSUME_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange declared<=d /\ source_bvarBound declared=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INST_PIS_SCOPED THEN MAP_EVERY EXISTS_TAC[`args:kexpr list`;`cty:kexpr`] THEN ASM_REWRITE_TAC[LE_0];ALL_TAC] THEN
  SUBGOAL_THEN `source_readCtorFields d nf declared=source_readFields d(MAP source_fvarTypeD fvs)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_OPENED_CTOR_FIELDS_BOUNDS THEN EXISTS_TAC `result:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_readCtorFields d nf declared=source_closedFields d 0(source_specializeFields args fs)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`args:kexpr list`;`ps:kexpr list`;`fs:kexpr list`;`body:kexpr`;`declared:kexpr`;`d:num`]
     SOURCE_SPECIALIZED_CTOR_FIELDS) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawTelescopeBounds d(LENGTH(args:kexpr list))fs /\
   source_rawTelescopeBounds 0(LENGTH(args:kexpr list))fs` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL[`ps:kexpr list`;`fs:kexpr list`;`body:kexpr`;`d:num`]SOURCE_PARAMETER_TAIL_FIELD_BOUNDS);
      MP_TAC(SPECL[`ps:kexpr list`;`fs:kexpr list`;`body:kexpr`;`0`]SOURCE_PARAMETER_TAIL_FIELD_BOUNDS)] THEN
    ASM_REWRITE_TAC[LE_0];ALL_TAC] THEN
  MP_TAC(SPECL[`args:kexpr list`;`fs:kexpr list`;`d:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]SOURCE_SPECIALIZED_FIELDS_FIT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_closedFields d(LENGTH(args:kexpr list))fs=fs` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_FIELDS_ZERO_RANGE THEN EXISTS_TAC `LENGTH(args:kexpr list)` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_MESON_TAC[]);;
let source_declared_field_fit_theorems=[
 "SOURCE_CLOSED_FIELDS_ZERO_RANGE",SOURCE_CLOSED_FIELDS_ZERO_RANGE;
 "SOURCE_SPECIALIZED_DECLARED_FIELD_FIT",SOURCE_SPECIALIZED_DECLARED_FIELD_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE DECLARED FIELD FIT VERIFIED] %s\n%!" name)source_declared_field_fit_theorems;;
