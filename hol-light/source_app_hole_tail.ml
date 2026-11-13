(* Replacing a matched parameter prefix retains every remaining index
   argument in order, using the original source application traversal. *)
open Con_leche;;
open Source_app_hole_shape;;
let SOURCE_APP_HOLE_EXTRA_NONE = prove
 (`!f b n e a. n<=LENGTH(getAppArgs e) ==> source_appHole f b n(EApp e a)=NONE`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `n<SUC(LENGTH(getAppArgs e))` ASSUME_TAC THENL [ASM_REWRITE_TAC[LT_SUC_LE];ALL_TAC] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)
    (ISPEC `source_appHole f b n(EApp e a)`(cases "option")) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`f:kname->klevel list->kexpr option`;`b:num`;`n:num`;`EApp e a`;`h:kexpr`]SOURCE_APP_HOLE_ARITY) THEN
  ASM_REWRITE_TAC[getAppArgs;LENGTH_APPEND;LENGTH;ADD_CLAUSES] THEN ASM_MESON_TAC[LT_REFL]);;
let SOURCE_REPLACE_APPS_TAIL = prove
 (`!args e f b n. n<=LENGTH(getAppArgs e) ==>
   source_replaceApps f b n(mkAppN e args)=
    mkAppN(source_replaceApps f b n e)(MAP(source_replaceApps f b n)args)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[mkAppN;MAP];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[mkAppN;MAP] THEN
  TRANS_TAC EQ_TRANS `mkAppN(source_replaceApps f b n(EApp e h))(MAP(source_replaceApps f b n)t)` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[getAppArgs;LENGTH_APPEND;LENGTH;ADD_CLAUSES;LE];
    ASM_SIMP_TAC[SOURCE_REPLACE_APPS;SOURCE_APP_HOLE_EXTRA_NONE]]);;
let SOURCE_REPLACE_MATCHED_PREFIX = prove
 (`!f b n e h args. source_appHole f b n e=SOME h ==>
   source_replaceApps f b n(mkAppN e args)=mkAppN h(MAP(source_replaceApps f b n)args)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(getAppArgs e)=n` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_APP_HOLE_ARITY];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_REPLACE_APPS_TAIL;SOURCE_REPLACE_APP_HOLE;LE_REFL]);;
let source_app_hole_tail_theorems=[
 "SOURCE_APP_HOLE_EXTRA_NONE",SOURCE_APP_HOLE_EXTRA_NONE;
 "SOURCE_REPLACE_APPS_TAIL",SOURCE_REPLACE_APPS_TAIL;
 "SOURCE_REPLACE_MATCHED_PREFIX",SOURCE_REPLACE_MATCHED_PREFIX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE APP HOLE TAIL VERIFIED] %s\n%!" name)source_app_hole_tail_theorems;;
