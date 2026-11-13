(* Canonical replacement preserves the telescope shell. Its last body has
   the member hole and index arity determined by the checked raw prefix. *)
open Con_leche;;
open Source_canonical_return_head;;
open Source_telescope_return_prefix;;
let SOURCE_PI_OPTION_FVAR = prove
 (`!opt e. (!h. opt=SOME h ==> ?i ty. h=EFVar i ty) /\ (!A B. ~(e=EForall A B)) ==>
   source_piResult(match opt with SOME h -> h | NONE -> e)=(match opt with SOME h -> h | NONE -> e)`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC(X_CHOOSE_THEN `h:kexpr` SUBST1_TAC)(ISPEC `opt:kexpr option`(cases "option")) THEN
  REWRITE_TAC[distinctness "option";injectivity "option"] THENL
   [MESON_TAC[SOURCE_PI_RESULT_NONPI];
    DISCH_THEN(CONJUNCTS_THEN2(MP_TAC o SPEC `h:kexpr`)(K ALL_TAC)) THEN REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num`(X_CHOOSE_THEN `ty:kexpr` SUBST1_TAC)) THEN REWRITE_TAC[SOURCE_PI_RESULT]]);;
let SOURCE_PI_RESULT_REPLACE_APPS = prove
 (`!e f b n. (!c us h. f c us=SOME h ==> ?i ty. h=EFVar i ty) ==>
   source_piResult(source_replaceApps f b n e)=source_replaceApps f b n(source_piResult e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_PI_RESULT];
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_PI_RESULT];
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_PI_RESULT];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_PI_RESULT] THEN
    MATCH_MP_TAC SOURCE_PI_OPTION_FVAR THEN REWRITE_TAC[distinctness "kexpr"] THEN
    ASM_MESON_TAC[SOURCE_APP_HOLE_ORIGIN];
    MAP_EVERY X_GEN_TAC[`a:kexpr`;`x:kexpr`] THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_PI_RESULT] THEN MATCH_MP_TAC SOURCE_PI_OPTION_FVAR THEN
    REWRITE_TAC[distinctness "kexpr"] THEN ASM_MESON_TAC[SOURCE_APP_HOLE_ORIGIN];
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_PI_RESULT];
    MAP_EVERY X_GEN_TAC[`A:kexpr`;`B:kexpr`] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_PI_RESULT] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_PI_RESULT];
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_PI_RESULT];
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_PI_RESULT]]);;
let SOURCE_PI_RESULT_CANON_APPS = prove
 (`!e names us np.
   source_piResult(source_replaceApps(source_nestCanonSub names us np)0 np e)=
   source_replaceApps(source_nestCanonSub names us np)0 np(source_piResult e)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_PI_RESULT_REPLACE_APPS THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CANON_SUB] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[distinctness "option";SOURCE_OPTION_MAP_SOME] THEN MESON_TAC[]);;
let SOURCE_CANONICAL_TELESCOPE_RETURN = prove
 (`!e np c us names m. source_returnPrefix np(source_piResult e)=SOME(c,us) /\ source_findIndex c names=SOME m ==>
   getAppFn(source_piResult(source_replaceApps(source_nestCanonSub names us np)0 np e))=EFVar(np+m)(ESort LZero) /\
   LENGTH(getAppArgs(source_piResult(source_replaceApps(source_nestCanonSub names us np)0 np e)))=
    LENGTH(getAppArgs(source_piResult e))-np`,
  REWRITE_TAC[SOURCE_PI_RESULT_CANON_APPS] THEN MESON_TAC[SOURCE_CANONICAL_RETURN_SHAPE]);;
let source_canonical_telescope_return_theorems=[
 "SOURCE_PI_OPTION_FVAR",SOURCE_PI_OPTION_FVAR;
 "SOURCE_PI_RESULT_REPLACE_APPS",SOURCE_PI_RESULT_REPLACE_APPS;
 "SOURCE_PI_RESULT_CANON_APPS",SOURCE_PI_RESULT_CANON_APPS;
 "SOURCE_CANONICAL_TELESCOPE_RETURN",SOURCE_CANONICAL_TELESCOPE_RETURN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CANONICAL TELESCOPE RETURN VERIFIED] %s\n%!" name)source_canonical_telescope_return_theorems;;
