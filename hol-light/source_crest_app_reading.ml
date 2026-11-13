(* Semantic congruence for the exact source application-prefix replacement.
   Its local replacement premise will be discharged by installed formers. *)
open Con_leche;;
open Source_nest_syntax;;
open Source_member_holes;;
let SOURCE_CLOSE_STACK_APPEND = prove
 (`!S cval env phi rho d xs x e.
   interp S cval env(source_closeN d(SUC(LENGTH xs))e)phi(vpush x(source_consValues xs rho))=
   interp S cval env(source_closeN d(LENGTH(APPEND xs[x]))e)phi(source_consValues(APPEND xs[x])rho)`,
  REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES;SOURCE_CONS_VALUES_APPEND;SOURCE_CONS_VALUES]);;
let SOURCE_REPLACE_APPS_READING = prove
 (`!e S cval env phi rho d f b n.
   (!t h xs. source_appHole f b n t=SOME h ==>
     interp S cval env(source_closeN d(LENGTH xs)h)phi(source_consValues xs rho)=
     interp S cval env(source_closeN d(LENGTH xs)t)phi(source_consValues xs rho)) ==>
   !xs. interp S cval env(source_closeN d(LENGTH xs)(source_replaceApps f b n e))phi(source_consValues xs rho)=
    interp S cval env(source_closeN d(LENGTH xs)e)phi(source_consValues xs rho)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_REPLACE_APPS];REWRITE_TAC[SOURCE_REPLACE_APPS];REWRITE_TAC[SOURCE_REPLACE_APPS];
    REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `xs:V list` THEN REWRITE_TAC[SOURCE_REPLACE_APPS] THEN
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)
     (ISPEC `source_appHole f b n(EConst a0 a1)`(cases "option")) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC[`a:kexpr`;`x:kexpr`] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `xs:V list` THEN
    REWRITE_TAC[SOURCE_REPLACE_APPS] THEN
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)
     (ISPEC `source_appHole f b n(EApp a x)`(cases "option")) THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[SOURCE_CLOSEN;interp] THEN ASM_MESON_TAC[];ASM_MESON_TAC[]];
    MAP_EVERY X_GEN_TAC[`a:kexpr`;`x:kexpr`] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `xs:V list` THEN
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_CLOSEN;interp] THEN
    SUBGOAL_THEN `interp S cval env(source_closeN d(LENGTH xs)(source_replaceApps f b n a))phi(source_consValues xs rho)=
     interp S cval env(source_closeN d(LENGTH xs)a)phi(source_consValues xs rho)` SUBST1_TAC THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:V` THEN
    REWRITE_TAC[SOURCE_CLOSE_STACK_APPEND] THEN ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC[`a:kexpr`;`x:kexpr`] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `xs:V list` THEN
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_CLOSEN;interp] THEN
    SUBGOAL_THEN `interp S cval env(source_closeN d(LENGTH xs)(source_replaceApps f b n a))phi(source_consValues xs rho)=
     interp S cval env(source_closeN d(LENGTH xs)a)phi(source_consValues xs rho)` SUBST1_TAC THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:V` THEN
    REWRITE_TAC[SOURCE_CLOSE_STACK_APPEND] THEN ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC[`a:kexpr`;`x:kexpr`;`body:kexpr`] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `xs:V list` THEN
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_CLOSEN;interp] THEN
    SUBGOAL_THEN `interp S cval env(source_closeN d(LENGTH xs)(source_replaceApps f b n x))phi(source_consValues xs rho)=
     interp S cval env(source_closeN d(LENGTH xs)x)phi(source_consValues xs rho)` SUBST1_TAC THENL
     [ASM_MESON_TAC[];REWRITE_TAC[SOURCE_CLOSE_STACK_APPEND] THEN ASM_MESON_TAC[]];
    REWRITE_TAC[SOURCE_REPLACE_APPS];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `xs:V list` THEN
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_CLOSEN;interp] THEN ASM_MESON_TAC[]]);;
let source_crest_app_reading_theorems=[
 "SOURCE_CLOSE_STACK_APPEND",SOURCE_CLOSE_STACK_APPEND;
 "SOURCE_REPLACE_APPS_READING",SOURCE_REPLACE_APPS_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CREST APP READING VERIFIED] %s\n%!" name)source_crest_app_reading_theorems;;
