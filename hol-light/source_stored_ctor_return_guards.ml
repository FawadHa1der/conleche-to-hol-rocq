(* Persist the actual checked constructor return guard and matched member
   position. It determines canonical return heads without a semantic oracle. *)
open Con_leche;;
open Source_stored_ctor_syntax_state;;
open Source_canonical_ctor_head;;
open Source_nonrecursive_syntax;;
let SOURCE_LFP_CTOR_RETURN_GUARD = new_definition
 `source_lfpCtorReturnGuard D m cv nf <=> cv_lparams cv=source_lfpLparams D /\
   ?support name ni. source_findIndex name(source_lfpNames D)=SOME m /\
    source_ctorReturnChecked support name(cv_lparams cv)(LENGTH(source_lfpParams D))ni cv nf`;;
let SOURCE_LFP_CTOR_RETURN_GUARDS = new_definition
 `source_lfpCtorReturnGuards D env <=> !m j fs.
   m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs ==>
   ?cv nf. source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_lfpCtorReturnGuard D m cv nf`;;
let SOURCE_LFP_CTOR_RETURN_GUARDS_EXTEND = prove
 (`!D env next. source_lfpCtorReturnGuards D env /\
   (!n ci. Env_find env n=SOME ci ==> Env_find next n=SOME ci) ==>
   source_lfpCtorReturnGuards D next`,
  REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_GUARDS] THEN MESON_TAC[]);;
let SOURCE_LFP_CTOR_RETURN_GUARDS_LOOKUP = prove
 (`!D env m j fs n cv np nf. source_lfpCtorReturnGuards D env /\ m<source_lfpMembers D /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\ source_nthOption(source_lfpCtorNames D m)j=SOME n /\
   Env_find env n=SOME(CICtor cv np nf) ==>
   cv_name cv=n /\ np=LENGTH(source_lfpParams D) /\ source_lfpCtorReturnGuard D m cv nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `source_lfpCtorReturnGuards D env` THEN
  REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_GUARDS] THEN
  DISCH_THEN(MP_TAC o SPECL[`m:num`;`j:num`;`fs:kexpr list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `actual:constant_val`(X_CHOOSE_THEN `fields:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `cv_name actual=n` ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `actual:constant_val=cv /\ LENGTH(source_lfpParams D)=np /\ (fields:num)=nf` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `Env_find env(cv_name actual)=SOME(CICtor actual(LENGTH(source_lfpParams D))fields)` THEN
    ASM_REWRITE_TAC[injectivity "option";injectivity "constant_info"] THEN MESON_TAC[];
    ASM_MESON_TAC[]]);;
let SOURCE_LFP_CTOR_RETURN_GUARD_HEAD = prove
 (`!D m cv nf canon fs body. source_lfpCtorReturnGuard D m cv nf /\ source_lfpCtorRawSyntax cv /\
   source_nestCanonCrest(source_lfpNames D)(MAP LParam(source_lfpLparams D))(LENGTH(source_lfpParams D))
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=SOME canon /\
   source_stripPis nf canon=SOME(fs,body) ==>
   m<source_lfpMembers D /\ getAppFn body=EFVar(LENGTH(source_lfpParams D)+m)(ESort LZero)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_GUARD;SOURCE_LFP_CTOR_RAW_SYNTAX;
    SOURCE_CLOSED_WITH_PARAMS] THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_LFP_MEMBERS] THEN ASM_MESON_TAC[SOURCE_FIND_INDEX_BOUND];
    MATCH_MP_TAC SOURCE_CANON_CTOR_RESULT_HEAD THEN
    MAP_EVERY EXISTS_TAC[`support:kenv`;`name:kname`;`ni:num`;`cv:constant_val`;`nf:num`;
      `MAP LParam(source_lfpLparams D)`;`source_lfpNames D`;`canon:kexpr`;`fs:kexpr list`] THEN
    ASM_REWRITE_TAC[LENGTH_MAP] THEN ASM_MESON_TAC[]]);;
let SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE = new_definition
 `source_lfpCtorReturnGuardCoverage env blocks <=> !D. MEM D blocks ==> source_lfpCtorReturnGuards D env`;;
let SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE_EMPTY = prove
 (`!env. source_lfpCtorReturnGuardCoverage env []`,
  REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE;MEM]);;
let SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE_EXTEND = prove
 (`!env next blocks. source_lfpCtorReturnGuardCoverage env blocks /\
   (!n ci. Env_find env n=SOME ci ==> Env_find next n=SOME ci) ==>
   source_lfpCtorReturnGuardCoverage next blocks`,
  REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE] THEN MESON_TAC[SOURCE_LFP_CTOR_RETURN_GUARDS_EXTEND]);;
let SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE_APPEND = prove
 (`!env blocks D. source_lfpCtorReturnGuardCoverage env blocks /\ source_lfpCtorReturnGuards D env ==>
   source_lfpCtorReturnGuardCoverage env(APPEND blocks[D])`,
  REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE;MEM_APPEND;MEM] THEN MESON_TAC[]);;
let source_stored_ctor_return_guards_theorems=[
 "SOURCE_LFP_CTOR_RETURN_GUARDS_EXTEND",SOURCE_LFP_CTOR_RETURN_GUARDS_EXTEND;
 "SOURCE_LFP_CTOR_RETURN_GUARDS_LOOKUP",SOURCE_LFP_CTOR_RETURN_GUARDS_LOOKUP;
 "SOURCE_LFP_CTOR_RETURN_GUARD_HEAD",SOURCE_LFP_CTOR_RETURN_GUARD_HEAD;
 "SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE_EMPTY",SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE_EMPTY;
 "SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE_EXTEND",SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE_EXTEND;
 "SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE_APPEND",SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE_APPEND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CTOR RETURN GUARDS VERIFIED] %s\n%!" name)source_stored_ctor_return_guards_theorems;;
