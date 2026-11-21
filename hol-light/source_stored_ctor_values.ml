(* Persistent constructor computation is distinct from membership in its
   declared type. The law uses the datum's frozen parameter/field spines
   and its actual injection, including erased proposition payloads. *)
open Con_leche;;
open Source_stored_lfp_data;;
open Source_resolution_reading;;
let SOURCE_LFP_CTOR_VALUE = new_definition
 `source_lfpCtorValue S D m j cv value <=>
   !phi us values xs fs.
   let psi=Level_substFn phi(cv_lparams cv)us in
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi(\i. st_empty S)(source_lfpParams D)values /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi
    (source_lfpFrame S D psi(source_consValues values(\i. st_empty S))
      (source_lfpCarrier S D psi(source_consValues values(\i. st_empty S))))fs xs ==>
   spine_apps S(value psi)(APPEND values xs)=source_lfpInjection D psi m j xs`;;
let SOURCE_LFP_CTOR_VALUES = new_definition
 `source_lfpCtorValues S D cval env <=> !m j fs.
   m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs ==>
   ?cv nf. source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_lfpCtorValue S D m j cv(cval(cv_name cv))`;;
let SOURCE_LFP_CTOR_VALUE_EQ = prove
 (`!S D m j cv v w. source_lfpCtorValue S D m j cv v /\ (!phi. w phi=v phi) ==>
   source_lfpCtorValue S D m j cv w`,
  REWRITE_TAC[SOURCE_LFP_CTOR_VALUE;LET_DEF;LET_END_DEF] THEN MESON_TAC[]);;
let SOURCE_LFP_CTOR_VALUES_RETAINED = prove
 (`!S D cval env next out. source_lfpCtorValues S D cval env /\ source_retainedNames cval env next out ==>
   source_lfpCtorValues S D next out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_CTOR_VALUES] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`j:num`;`fs:kexpr list`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`m:num`;`j:num`;`fs:kexpr list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `Env_find out(cv_name cv)=Env_find env(cv_name cv) /\
    (!phi. (next:kname->(kname->num)->V)(cv_name cv)phi=cval(cv_name cv)phi)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RETAINED_NAMES;SOURCE_RESOLVED;distinctness "option"];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`cv:constant_val`;`nf:num`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_LFP_CTOR_VALUE_EQ THEN EXISTS_TAC `(cval:kname->(kname->num)->V)(cv_name cv)` THEN ASM_REWRITE_TAC[]);;
let SOURCE_LFP_CTOR_VALUES_LOOKUP = prove
 (`!S D cval env m j fs n cv np nf.
   source_lfpCtorValues S D cval env /\ m<source_lfpMembers D /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\ source_nthOption(source_lfpCtorNames D m)j=SOME n /\
   Env_find env n=SOME(CICtor cv np nf) ==>
   cv_name cv=n /\ np=LENGTH(source_lfpParams D) /\ source_lfpCtorValue S D m j cv(cval n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `source_lfpCtorValues S D cval env` THEN
  REWRITE_TAC[SOURCE_LFP_CTOR_VALUES] THEN DISCH_THEN(MP_TAC o SPECL[`m:num`;`j:num`;`fs:kexpr list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `actual:constant_val`(X_CHOOSE_THEN `fields:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `cv_name actual=n` ASSUME_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `actual:constant_val=cv /\ LENGTH(source_lfpParams D)=np /\ (fields:num)=nf` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `Env_find env(cv_name actual)=SOME(CICtor actual(LENGTH(source_lfpParams D))fields)` THEN
    ASM_REWRITE_TAC[injectivity "option";injectivity "constant_info"] THEN MESON_TAC[];ASM_MESON_TAC[]]);;
let SOURCE_LFP_CTOR_VALUE_COVERAGE = new_definition
 `source_lfpCtorValueCoverage S cval env blocks <=> !D. MEM D blocks ==> source_lfpCtorValues S D cval env`;;
let SOURCE_LFP_CTOR_VALUE_COVERAGE_EMPTY = prove
 (`!S cval env. source_lfpCtorValueCoverage S cval env []`,
  REWRITE_TAC[SOURCE_LFP_CTOR_VALUE_COVERAGE;MEM]);;
let SOURCE_LFP_CTOR_VALUE_COVERAGE_RETAINED = prove
 (`!S cval env next out blocks. source_lfpCtorValueCoverage S cval env blocks /\ source_retainedNames cval env next out ==>
   source_lfpCtorValueCoverage S next out blocks`,
  REWRITE_TAC[SOURCE_LFP_CTOR_VALUE_COVERAGE] THEN MESON_TAC[SOURCE_LFP_CTOR_VALUES_RETAINED]);;
let SOURCE_LFP_CTOR_VALUE_COVERAGE_APPEND = prove
 (`!S cval env blocks D. source_lfpCtorValueCoverage S cval env blocks /\ source_lfpCtorValues S D cval env ==>
   source_lfpCtorValueCoverage S cval env(APPEND blocks[D])`,
  REWRITE_TAC[SOURCE_LFP_CTOR_VALUE_COVERAGE;MEM_APPEND;MEM] THEN MESON_TAC[]);;
let source_stored_ctor_values_theorems=[
 "SOURCE_LFP_CTOR_VALUE_EQ",SOURCE_LFP_CTOR_VALUE_EQ;
 "SOURCE_LFP_CTOR_VALUES_RETAINED",SOURCE_LFP_CTOR_VALUES_RETAINED;
 "SOURCE_LFP_CTOR_VALUES_LOOKUP",SOURCE_LFP_CTOR_VALUES_LOOKUP;
 "SOURCE_LFP_CTOR_VALUE_COVERAGE_EMPTY",SOURCE_LFP_CTOR_VALUE_COVERAGE_EMPTY;
 "SOURCE_LFP_CTOR_VALUE_COVERAGE_RETAINED",SOURCE_LFP_CTOR_VALUE_COVERAGE_RETAINED;
 "SOURCE_LFP_CTOR_VALUE_COVERAGE_APPEND",SOURCE_LFP_CTOR_VALUE_COVERAGE_APPEND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CTOR VALUES VERIFIED] %s\n%!" name)source_stored_ctor_values_theorems;;
