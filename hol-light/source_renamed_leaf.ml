(* Renaming preserves the application head and transports the exact
   index-argument spine of the generated recursive field leaf. *)
open Con_leche;;
open Source_free_renaming;;
open Source_erased_return_shape;;
let SOURCE_RENAME_FREE_HEAD = prove
 (`!e f. getAppFn(source_renameFree f e)=source_renameFree f(getAppFn e)`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[getAppFn;SOURCE_RENAME_FREE_CLAUSES] THEN MESON_TAC[]);;
let SOURCE_RENAME_FREE_ARGS = prove
 (`!e f. getAppArgs(source_renameFree f e)=MAP(source_renameFree f)(getAppArgs e)`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[getAppArgs;SOURCE_RENAME_FREE_CLAUSES;MAP;MAP_APPEND] THEN MESON_TAC[]);;
let SOURCE_ERASE_CONST_REFLECT = prove
 (`!e n us. source_eraseFVarTys e=EConst n us ==> e=EConst n us`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;distinctness "kexpr";injectivity "kexpr"] THEN MESON_TAC[]);;
let SOURCE_RENAMED_LEAF_SHAPE = prove
 (`!leaf generated f n us.
   source_renameFree f leaf=source_eraseFVarTys generated /\ getAppFn leaf=EConst n us ==>
   getAppFn generated=EConst n us /\
    MAP(source_renameFree f)(getAppArgs leaf)=MAP source_eraseFVarTys(getAppArgs generated)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_ERASE_CONST_REFLECT THEN
    MP_TAC(AP_TERM `getAppFn`(ASSUME `source_renameFree f leaf=source_eraseFVarTys generated`)) THEN
    ASM_REWRITE_TAC[SOURCE_RENAME_FREE_HEAD;SOURCE_ERASE_APP_HEAD;SOURCE_RENAME_FREE_CLAUSES] THEN MESON_TAC[];
    MP_TAC(AP_TERM `getAppArgs`(ASSUME `source_renameFree f leaf=source_eraseFVarTys generated`)) THEN
    REWRITE_TAC[SOURCE_RENAME_FREE_ARGS;SOURCE_ERASE_APP_ARGS]]);;
let source_renamed_leaf_theorems=[
 "SOURCE_RENAME_FREE_HEAD",SOURCE_RENAME_FREE_HEAD;
 "SOURCE_RENAME_FREE_ARGS",SOURCE_RENAME_FREE_ARGS;
 "SOURCE_ERASE_CONST_REFLECT",SOURCE_ERASE_CONST_REFLECT;
 "SOURCE_RENAMED_LEAF_SHAPE",SOURCE_RENAMED_LEAF_SHAPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RENAMED LEAF VERIFIED] %s\n%!" name)source_renamed_leaf_theorems;;
