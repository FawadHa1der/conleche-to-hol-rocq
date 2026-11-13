(* The exact prefix matcher consumes precisely its parameter count and can
   replace only a constant-headed application node. *)
open Con_leche;;
open Source_nest_syntax;;
let SOURCE_PH_APP_ARITY = prove
 (`!n b e c us. source_phApp b e n=SOME(c,us) ==> LENGTH(getAppArgs e)=n`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_PH_APP;distinctness "option";getAppArgs;LENGTH];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PH_APP;distinctness "option"] THEN
  STRUCT_CASES_TAC(ISPEC `a1:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[distinctness "option"] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[distinctness "option";getAppArgs;LENGTH_APPEND;LENGTH;ADD_CLAUSES;SUC_INJ] THEN
  DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC[`b:num`;`c:kname`;`us:klevel list`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_PH_APP_SHAPE = prove
 (`!n b e c us. source_phApp b e n=SOME(c,us) ==>
   (?name levels. e=EConst name levels) \/ (?f a. e=EApp f a)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PH_APP;distinctness "option";distinctness "kexpr";injectivity "kexpr"] THEN MESON_TAC[]);;
let SOURCE_APP_HOLE_ARITY = prove
 (`!f b n e h. source_appHole f b n e=SOME h ==> LENGTH(getAppArgs e)=n`,
  REWRITE_TAC[SOURCE_APP_HOLE;SOURCE_OPTION_BIND_SOME] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_PH_APP_ARITY THEN
  MAP_EVERY EXISTS_TAC[`b:num`;`FST(a:kname#klevel list)`;`SND(a:kname#klevel list)`] THEN ASM_REWRITE_TAC[PAIR]);;
let SOURCE_REPLACE_APP_HOLE = prove
 (`!f b n e h. source_appHole f b n e=SOME h ==> source_replaceApps f b n e=h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(?c us. e=EConst c us) \/ (?a x. e=EApp a x)`
    (DISJ_CASES_THEN(REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)) THENL
   [UNDISCH_TAC `source_appHole f b n e=SOME h` THEN
    REWRITE_TAC[SOURCE_APP_HOLE;SOURCE_OPTION_BIND_SOME] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:kname#klevel list` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC SOURCE_PH_APP_SHAPE THEN MAP_EVERY EXISTS_TAC[`n:num`;`b:num`;`FST(q:kname#klevel list)`;`SND(q:kname#klevel list)`] THEN
    ASM_REWRITE_TAC[PAIR];
    ASM_REWRITE_TAC[SOURCE_REPLACE_APPS];ASM_REWRITE_TAC[SOURCE_REPLACE_APPS]]);;
let source_app_hole_shape_theorems=[
 "SOURCE_PH_APP_ARITY",SOURCE_PH_APP_ARITY;
 "SOURCE_PH_APP_SHAPE",SOURCE_PH_APP_SHAPE;
 "SOURCE_APP_HOLE_ARITY",SOURCE_APP_HOLE_ARITY;
 "SOURCE_REPLACE_APP_HOLE",SOURCE_REPLACE_APP_HOLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE APP HOLE SHAPE VERIFIED] %s\n%!" name)source_app_hole_shape_theorems;;
