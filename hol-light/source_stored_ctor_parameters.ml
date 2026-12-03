(* Retained constructor parameters share the datum's checked common
   telescope. This companion is constructed from the source domain checks;
   it is separate from field-fit and constructor-computation companions. *)
open Con_leche;;
open Source_stored_lfp_data;;
open Source_former_parameters;;
open Source_resolution_fields;;
let SOURCE_LFP_CTOR_PARAM_LAW = new_definition
 `source_lfpCtorParamLaw S D cv cval env <=>
   cv_lparams cv=source_lfpLparams D /\
   ALL(source_constsResolve env)(source_formerParameters(LENGTH(source_lfpParams D))cv) /\
   (!phi values.
    source_spineFit S cval env phi(\i. st_empty S)(source_formerParameters(LENGTH(source_lfpParams D))cv)values <=>
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(\i. st_empty S)(source_lfpParams D)values)`;;
let SOURCE_LFP_CTOR_PARAMETERS = new_definition
 `source_lfpCtorParameters S D cval env <=> !m j fs.
   m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs ==>
   ?cv nf. source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_lfpCtorParamLaw S D cv cval env`;;
let SOURCE_LFP_CTOR_PARAM_LAW_RETAINED = prove
 (`!S D cv cval env next out. source_lfpCtorParamLaw S D cv cval env /\
   source_retainedNames cval env next out ==> source_lfpCtorParamLaw S D cv next out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_CTOR_PARAM_LAW] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_RESOLVE_LOOKUP_GROWTH THEN EXISTS_TAC `env:kenv` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `source_retainedNames cval env next out` THEN
      REWRITE_TAC[SOURCE_RETAINED_NAMES;SOURCE_LOOKUP_GROWTH;SOURCE_RESOLVED] THEN MESON_TAC[distinctness "option"];
      ASM_MESON_TAC[ALL_MEM]];
    REPEAT GEN_TAC THEN
    MP_TAC(SPECL[`source_formerParameters(LENGTH(source_lfpParams D))cv`;`S:st_ops`;
      `cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;`out:kenv`;`phi:kname->num`;
      `\i:num. st_empty S`;`values:V list`]SOURCE_RESOLVED_SPINE_FIT) THEN ASM_REWRITE_TAC[]]);;
let SOURCE_LFP_CTOR_PARAMETERS_RETAINED = prove
 (`!S D cval env next out. source_lfpCtorParameters S D cval env /\ source_retainedNames cval env next out ==>
   source_lfpCtorParameters S D next out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_CTOR_PARAMETERS] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`j:num`;`fs:kexpr list`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`m:num`;`j:num`;`fs:kexpr list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`cv:constant_val`;`nf:num`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_RETAINED_NAMES;SOURCE_RESOLVED;distinctness "option"];
    MATCH_MP_TAC SOURCE_LFP_CTOR_PARAM_LAW_RETAINED THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_LFP_CTOR_PARAMETERS_LOOKUP = prove
 (`!S D cval env m j fs n cv np nf.
   source_lfpCtorParameters S D cval env /\ m<source_lfpMembers D /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\ source_nthOption(source_lfpCtorNames D m)j=SOME n /\
   Env_find env n=SOME(CICtor cv np nf) ==>
   cv_name cv=n /\ np=LENGTH(source_lfpParams D) /\ source_lfpCtorParamLaw S D cv cval env`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `source_lfpCtorParameters S D cval env` THEN
  REWRITE_TAC[SOURCE_LFP_CTOR_PARAMETERS] THEN DISCH_THEN(MP_TAC o SPECL[`m:num`;`j:num`;`fs:kexpr list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `actual:constant_val`(X_CHOOSE_THEN `fields:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `cv_name actual=n` ASSUME_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `actual:constant_val=cv /\ LENGTH(source_lfpParams D)=np /\ (fields:num)=nf` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `Env_find env(cv_name actual)=SOME(CICtor actual(LENGTH(source_lfpParams D))fields)` THEN
    ASM_REWRITE_TAC[injectivity "option";injectivity "constant_info"] THEN MESON_TAC[];ASM_MESON_TAC[]]);;
let SOURCE_LFP_CTOR_PARAMETER_COVERAGE = new_definition
 `source_lfpCtorParameterCoverage S cval env blocks <=> !D. MEM D blocks ==> source_lfpCtorParameters S D cval env`;;
let SOURCE_LFP_CTOR_PARAMETER_COVERAGE_EMPTY = prove
 (`!S cval env. source_lfpCtorParameterCoverage S cval env []`,
  REWRITE_TAC[SOURCE_LFP_CTOR_PARAMETER_COVERAGE;MEM]);;
let SOURCE_LFP_CTOR_PARAMETER_COVERAGE_RETAINED = prove
 (`!S cval env next out blocks. source_lfpCtorParameterCoverage S cval env blocks /\ source_retainedNames cval env next out ==>
   source_lfpCtorParameterCoverage S next out blocks`,
  REWRITE_TAC[SOURCE_LFP_CTOR_PARAMETER_COVERAGE] THEN MESON_TAC[SOURCE_LFP_CTOR_PARAMETERS_RETAINED]);;
let SOURCE_LFP_CTOR_PARAMETER_COVERAGE_APPEND = prove
 (`!S cval env blocks D. source_lfpCtorParameterCoverage S cval env blocks /\ source_lfpCtorParameters S D cval env ==>
   source_lfpCtorParameterCoverage S cval env(APPEND blocks[D])`,
  REWRITE_TAC[SOURCE_LFP_CTOR_PARAMETER_COVERAGE;MEM_APPEND;MEM] THEN MESON_TAC[]);;
let source_stored_ctor_parameters_theorems=[
 "SOURCE_LFP_CTOR_PARAM_LAW_RETAINED",SOURCE_LFP_CTOR_PARAM_LAW_RETAINED;
 "SOURCE_LFP_CTOR_PARAMETERS_RETAINED",SOURCE_LFP_CTOR_PARAMETERS_RETAINED;
 "SOURCE_LFP_CTOR_PARAMETERS_LOOKUP",SOURCE_LFP_CTOR_PARAMETERS_LOOKUP;
 "SOURCE_LFP_CTOR_PARAMETER_COVERAGE_EMPTY",SOURCE_LFP_CTOR_PARAMETER_COVERAGE_EMPTY;
 "SOURCE_LFP_CTOR_PARAMETER_COVERAGE_RETAINED",SOURCE_LFP_CTOR_PARAMETER_COVERAGE_RETAINED;
 "SOURCE_LFP_CTOR_PARAMETER_COVERAGE_APPEND",SOURCE_LFP_CTOR_PARAMETER_COVERAGE_APPEND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CTOR PARAMETERS VERIFIED] %s\n%!" name)source_stored_ctor_parameters_theorems;;
