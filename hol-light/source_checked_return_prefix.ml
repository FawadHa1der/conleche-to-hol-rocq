(* The successful raw constructor checks identify the canonical return
   prefix before any positivity normalization or field-depth choice. *)
open Con_leche;;
open Source_crest_canonical_erasure;;
open Source_opened_placeholders;;
open Source_telescope_return_prefix;;
open Source_ctor_return_guards;;
let SOURCE_OPEN_PHS_SNOC = prove
 (`!n d. source_openPhs(SUC n)d=APPEND(source_openPhs n d)[EFVar(d+n)(ESort LZero)]`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PHS;APPEND;ADD_CLAUSES];
    GEN_TAC THEN ONCE_REWRITE_TAC[SOURCE_OPEN_PHS] THEN ASM_REWRITE_TAC[APPEND;ADD_CLAUSES]]);;
let SOURCE_PH_APP_OPEN_PHS = prove
 (`!n b c us. source_phApp b(mkAppN(EConst c us)(source_openPhs n b))n=SOME(c,us)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PHS;SOURCE_PH_APP;mkAppN];
    REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[SOURCE_OPEN_PHS_SNOC] THEN
    ASM_REWRITE_TAC[MKAPPN_APPEND;mkAppN;SOURCE_PH_APP]]);;
let SOURCE_ERASE_MKAPPN = prove
 (`!args f. source_eraseFVarTys(mkAppN f args)=mkAppN(source_eraseFVarTys f)(MAP source_eraseFVarTys args)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[mkAppN;MAP] THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS]);;
let SOURCE_PH_APP_OPENED_PARAMETERS = prove
 (`!n e vars tail c us. source_openPisAtFvars n e 0=SOME(vars,tail) ==>
   source_phApp 0(mkAppN(EConst c us)vars)n=SOME(c,us)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM SOURCE_PH_APP_ERASE] THEN REWRITE_TAC[SOURCE_ERASE_MKAPPN] THEN
  SUBGOAL_THEN `MAP source_eraseFVarTys vars=source_openPhs n 0` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_ERASED_VARIABLES];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_PH_APP_OPEN_PHS]);;
let SOURCE_CHECKED_CTOR_SPECIALIZED_PREFIX = prove
 (`!support c lps np ni cv nf.
   source_ctorReturnChecked support c lps np ni cv nf ==>
   ?pvars after. source_openPisAtFvars np(cv_type cv)0=SOME(pvars,after) /\
    source_returnPrefix np(source_piResult after)=SOME(c,MAP LParam lps)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTOR_RETURN_CHECKED] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`pvars:kexpr list`;`after:kexpr`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_returnPrefix np(source_piResult body)=source_returnPrefix np(source_piResult after)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_OPEN_PIS_RETURN_PREFIX THEN
    MAP_EVERY EXISTS_TAC[`nf:num`;`np:num`;`xvars:kexpr list`] THEN ASM_REWRITE_TAC[LE_REFL];ALL_TAC] THEN
  SUBGOAL_THEN `source_piResult body=body` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PI_RESULT_NONPI THEN ASM_MESON_TAC[getAppFn;distinctness "kexpr"];ALL_TAC] THEN
  SUBGOAL_THEN `source_returnPrefix np body=SOME(c,MAP LParam lps)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_RETURN_PREFIX] THEN MATCH_MP_TAC SOURCE_PH_APP_OPENED_PARAMETERS THEN
    MAP_EVERY EXISTS_TAC[`cv_type cv`;`after:kexpr`] THEN ASM_REWRITE_TAC[];ASM_MESON_TAC[]]);;
let source_checked_return_prefix_theorems=[
 "SOURCE_OPEN_PHS_SNOC",SOURCE_OPEN_PHS_SNOC;
 "SOURCE_PH_APP_OPEN_PHS",SOURCE_PH_APP_OPEN_PHS;
 "SOURCE_ERASE_MKAPPN",SOURCE_ERASE_MKAPPN;
 "SOURCE_PH_APP_OPENED_PARAMETERS",SOURCE_PH_APP_OPENED_PARAMETERS;
 "SOURCE_CHECKED_CTOR_SPECIALIZED_PREFIX",SOURCE_CHECKED_CTOR_SPECIALIZED_PREFIX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CHECKED RETURN PREFIX VERIFIED] %s\n%!" name)source_checked_return_prefix_theorems;;
