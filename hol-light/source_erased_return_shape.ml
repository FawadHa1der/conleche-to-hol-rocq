(* Exact result-head and arity facts for annotation erasure. *)
open Con_leche;;
open Source_crest_canonical_erasure;;
open Source_canonical_return_head;;
let SOURCE_ERASE_PI_RESULT = prove
 (`!e. source_eraseFVarTys(source_piResult e)=source_piResult(source_eraseFVarTys e)`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_PI_RESULT;SOURCE_ERASE_FVAR_TYS;
    SOURCE_REPLACE_FVARS] THEN REWRITE_TAC[GSYM SOURCE_ERASE_FVAR_TYS] THEN MESON_TAC[]);;
let SOURCE_ERASE_APP_HEAD = prove
 (`!e. getAppFn(source_eraseFVarTys e)=source_eraseFVarTys(getAppFn e)`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[getAppFn;SOURCE_ERASE_FVAR_TYS;
    SOURCE_REPLACE_FVARS] THEN REWRITE_TAC[GSYM SOURCE_ERASE_FVAR_TYS] THEN MESON_TAC[]);;
let SOURCE_ERASE_APP_ARGS = prove
 (`!e. getAppArgs(source_eraseFVarTys e)=MAP source_eraseFVarTys(getAppArgs e)`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[getAppArgs;SOURCE_ERASE_FVAR_TYS;
    SOURCE_REPLACE_FVARS;MAP;MAP_APPEND] THEN REWRITE_TAC[GSYM SOURCE_ERASE_FVAR_TYS] THEN MESON_TAC[]);;
let SOURCE_ERASE_RETURN_PREFIX = prove
 (`!np e. source_returnPrefix np(source_eraseFVarTys e)=source_returnPrefix np e`,
  REWRITE_TAC[SOURCE_RETURN_PREFIX;SOURCE_ERASE_APP_HEAD;SOURCE_ERASE_APP_ARGS;SOURCE_TAKE_MAP;
    GSYM SOURCE_ERASE_MKAPPN;SOURCE_PH_APP_ERASE]);;
let SOURCE_ERASE_FVAR_REFLECT = prove
 (`!e i. source_eraseFVarTys e=EFVar i(ESort LZero) ==> ?ty. e=EFVar i ty`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;distinctness "kexpr";
    injectivity "kexpr"] THEN MESON_TAC[]);;
let SOURCE_ERASE_RETURN_SHAPE = prove
 (`!e i n. getAppFn(source_piResult(source_eraseFVarTys e))=EFVar i(ESort LZero) /\
   LENGTH(getAppArgs(source_piResult(source_eraseFVarTys e)))=n ==>
   (?ty. getAppFn(source_piResult e)=EFVar i ty) /\ LENGTH(getAppArgs(source_piResult e))=n`,
  REWRITE_TAC[GSYM SOURCE_ERASE_PI_RESULT;SOURCE_ERASE_APP_HEAD;SOURCE_ERASE_APP_ARGS;LENGTH_MAP] THEN
  MESON_TAC[SOURCE_ERASE_FVAR_REFLECT]);;
let source_erased_return_shape_theorems=[
 "SOURCE_ERASE_PI_RESULT",SOURCE_ERASE_PI_RESULT;
 "SOURCE_ERASE_APP_HEAD",SOURCE_ERASE_APP_HEAD;
 "SOURCE_ERASE_APP_ARGS",SOURCE_ERASE_APP_ARGS;
 "SOURCE_ERASE_RETURN_PREFIX",SOURCE_ERASE_RETURN_PREFIX;
 "SOURCE_ERASE_FVAR_REFLECT",SOURCE_ERASE_FVAR_REFLECT;
 "SOURCE_ERASE_RETURN_SHAPE",SOURCE_ERASE_RETURN_SHAPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ERASED RETURN SHAPE VERIFIED] %s\n%!" name)source_erased_return_shape_theorems;;
