(* The raw constructor's existing full telescope check supplies its exact
   parameter prefix; no additional runtime telescope test is introduced. *)
open Con_leche;;
open Source_ctor_parameter_fit;;
let SOURCE_STRIP_PIS_PREFIX_EXISTS = prove
 (`!n m e q. source_stripPis(n+m)e=SOME q ==> ?fs rest. source_stripPis n e=SOME(fs,rest)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES;SOURCE_STRIP_PIS] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[ADD_CLAUSES;SOURCE_STRIP_PIS;distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `parts:kexpr list#kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?fs rest. source_stripPis n a1=SOME(fs,rest)`
    (X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `rest:kexpr` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];MAP_EVERY EXISTS_TAC[`CONS(a0:kexpr)fs`;`rest:kexpr`;`(fs:kexpr list,rest:kexpr)`] THEN ASM_REWRITE_TAC[FST;SND]]);;
let SOURCE_SUM_CTOR_PARAMETER_PARTS = prove
 (`!r support env t lps np ni s prop large cv nf cvTa checked.
   source_checkSumCtor r support env t lps np ni s prop large cv nf cvTa=INR checked ==>
   ?fs rest vars tail. source_stripPis np(cv_type cv)=SOME(fs,rest) /\
    source_openPisAtFvars np(cv_type cv)0=SOME(vars,tail)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_ctorReturnChecked support t lps np ni cv nf` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SUM_CTOR_RETURN_CHECKED];ALL_TAC] THEN
  UNDISCH_TAC `source_ctorReturnChecked support t lps np ni cv nf` THEN REWRITE_TAC[SOURCE_CTOR_RETURN_CHECKED] THEN
  DISCH_THEN(X_CHOOSE_THEN `raw:kexpr list#kexpr`(X_CHOOSE_THEN `vars:kexpr list`(X_CHOOSE_THEN `tail:kexpr`
    (X_CHOOSE_THEN `xvars:kexpr list`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `?fs rest. source_stripPis np(cv_type cv)=SOME(fs,rest)`
    (X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `rest:kexpr` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_STRIP_PIS_PREFIX_EXISTS];
    MAP_EVERY EXISTS_TAC[`fs:kexpr list`;`rest:kexpr`;`vars:kexpr list`;`tail:kexpr`] THEN ASM_REWRITE_TAC[]]);;
let source_ctor_parameter_exists_theorems=[
 "SOURCE_STRIP_PIS_PREFIX_EXISTS",SOURCE_STRIP_PIS_PREFIX_EXISTS;
 "SOURCE_SUM_CTOR_PARAMETER_PARTS",SOURCE_SUM_CTOR_PARAMETER_PARTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR PARAMETER EXISTS VERIFIED] %s\n%!" name)source_ctor_parameter_exists_theorems;;
