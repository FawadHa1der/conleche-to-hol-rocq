(* Retain the accepted constructor return guard at its exact stored member
   index arity. This separate syntax companion includes zero-index members. *)
open Con_leche;;
open Source_stored_ctor_syntax_state;;
open Source_canonical_ctor_head;;
open Source_nonrecursive_syntax;;
open Source_stored_ctor_return_guards;;
let SOURCE_LFP_CTOR_RETURN_ARITY = new_definition
 `source_lfpCtorReturnArity D m cv nf <=> cv_lparams cv=source_lfpLparams D /\
   ?support name. source_findIndex name(source_lfpNames D)=SOME m /\
    source_ctorReturnChecked support name(cv_lparams cv)(LENGTH(source_lfpParams D))(LENGTH(source_lfpIndices D m))cv nf`;;
let SOURCE_LFP_CTOR_RETURN_ARITIES = new_definition
 `source_lfpCtorReturnArities D env <=> !m j fs.
   m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs ==>
   ?cv nf. source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_lfpCtorReturnArity D m cv nf`;;
let SOURCE_LFP_CTOR_RETURN_ARITIES_EXTEND = prove
 (`!D env next. source_lfpCtorReturnArities D env /\
   (!n ci. Env_find env n=SOME ci ==> Env_find next n=SOME ci) ==>
   source_lfpCtorReturnArities D next`,
  REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_ARITIES] THEN MESON_TAC[]);;
let SOURCE_LFP_CTOR_RETURN_ARITIES_LOOKUP = prove
 (`!D env m j fs n cv np nf. source_lfpCtorReturnArities D env /\ m<source_lfpMembers D /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\ source_nthOption(source_lfpCtorNames D m)j=SOME n /\
   Env_find env n=SOME(CICtor cv np nf) ==>
   cv_name cv=n /\ np=LENGTH(source_lfpParams D) /\ source_lfpCtorReturnArity D m cv nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `source_lfpCtorReturnArities D env` THEN
  REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_ARITIES] THEN
  DISCH_THEN(MP_TAC o SPECL[`m:num`;`j:num`;`fs:kexpr list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `actual:constant_val`(X_CHOOSE_THEN `fields:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `cv_name actual=n` ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `actual:constant_val=cv /\ LENGTH(source_lfpParams D)=np /\ (fields:num)=nf` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `Env_find env(cv_name actual)=SOME(CICtor actual(LENGTH(source_lfpParams D))fields)` THEN
    ASM_REWRITE_TAC[injectivity "option";injectivity "constant_info"] THEN MESON_TAC[];
    ASM_MESON_TAC[]]);;
let SOURCE_LFP_CTOR_RETURN_ARITY_GUARD = prove
 (`!D m cv nf. source_lfpCtorReturnArity D m cv nf ==> source_lfpCtorReturnGuard D m cv nf`,
  REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_ARITY;SOURCE_LFP_CTOR_RETURN_GUARD] THEN MESON_TAC[]);;
let SOURCE_LFP_CTOR_RETURN_ARITY_COVERAGE = new_definition
 `source_lfpCtorReturnArityCoverage env blocks <=> !D. MEM D blocks ==> source_lfpCtorReturnArities D env`;;
let SOURCE_LFP_CTOR_RETURN_ARITY_COVERAGE_EMPTY = prove
 (`!env. source_lfpCtorReturnArityCoverage env []`,
  REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_ARITY_COVERAGE;MEM]);;
let SOURCE_LFP_CTOR_RETURN_ARITY_COVERAGE_EXTEND = prove
 (`!env next blocks. source_lfpCtorReturnArityCoverage env blocks /\
   (!n ci. Env_find env n=SOME ci ==> Env_find next n=SOME ci) ==>
   source_lfpCtorReturnArityCoverage next blocks`,
  REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_ARITY_COVERAGE] THEN MESON_TAC[SOURCE_LFP_CTOR_RETURN_ARITIES_EXTEND]);;
let SOURCE_LFP_CTOR_RETURN_ARITY_COVERAGE_APPEND = prove
 (`!env blocks D. source_lfpCtorReturnArityCoverage env blocks /\ source_lfpCtorReturnArities D env ==>
   source_lfpCtorReturnArityCoverage env(APPEND blocks[D])`,
  REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_ARITY_COVERAGE;MEM_APPEND;MEM] THEN MESON_TAC[]);;
let source_stored_ctor_return_arities_theorems=[
 "SOURCE_LFP_CTOR_RETURN_ARITIES_EXTEND",SOURCE_LFP_CTOR_RETURN_ARITIES_EXTEND;
 "SOURCE_LFP_CTOR_RETURN_ARITIES_LOOKUP",SOURCE_LFP_CTOR_RETURN_ARITIES_LOOKUP;
 "SOURCE_LFP_CTOR_RETURN_ARITY_GUARD",SOURCE_LFP_CTOR_RETURN_ARITY_GUARD;
 "SOURCE_LFP_CTOR_RETURN_ARITY_COVERAGE_EMPTY",SOURCE_LFP_CTOR_RETURN_ARITY_COVERAGE_EMPTY;
 "SOURCE_LFP_CTOR_RETURN_ARITY_COVERAGE_EXTEND",SOURCE_LFP_CTOR_RETURN_ARITY_COVERAGE_EXTEND;
 "SOURCE_LFP_CTOR_RETURN_ARITY_COVERAGE_APPEND",SOURCE_LFP_CTOR_RETURN_ARITY_COVERAGE_APPEND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CTOR RETURN ARITIES VERIFIED] %s\n%!" name)source_stored_ctor_return_arities_theorems;;
