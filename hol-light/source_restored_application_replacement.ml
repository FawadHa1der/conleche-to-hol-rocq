(* Whole-application canonicalization preserves the restored expression
   whenever each actually matched replacement has the same restoration. *)
open Con_leche;;
open Source_nest_syntax;;
open Source_target_params;;
let SOURCE_RESTORED_REPLACE_APPS = prove
 (`!e f g b n.
   (!sub h. source_appHole g b n sub=SOME h ==>
    source_eraseFVarTys(source_replaceFVars f h)=source_eraseFVarTys(source_replaceFVars f sub)) ==>
   source_eraseFVarTys(source_replaceFVars f(source_replaceApps g b n e))=
    source_eraseFVarTys(source_replaceFVars f e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_REPLACE_APPS];
    REWRITE_TAC[SOURCE_REPLACE_APPS];
    REWRITE_TAC[SOURCE_REPLACE_APPS];
    MAP_EVERY X_GEN_TAC[`name:kname`;`us:klevel list`;`f:num->kexpr option`;
     `g:kname->klevel list->kexpr option`;`b:num`;`n:num`] THEN DISCH_TAC THEN
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)
     (ISPEC `source_appHole g b n(EConst name us)`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_REPLACE_APPS] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC[`left:kexpr`;`right:kexpr`] THEN
    DISCH_THEN(CONJUNCTS_THEN2(LABEL_TAC "left_ih")(LABEL_TAC "right_ih")) THEN
    MAP_EVERY X_GEN_TAC[`f:num->kexpr option`;`g:kname->klevel list->kexpr option`;`b:num`;`n:num`] THEN DISCH_TAC THEN
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)
     (ISPEC `source_appHole g b n(EApp left right)`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_REPLACE_APPS] THENL
     [SUBGOAL_THEN `source_eraseFVarTys(source_replaceFVars f(source_replaceApps g b n left))=
        source_eraseFVarTys(source_replaceFVars f left)` ASSUME_TAC THENL
       [USE_THEN "left_ih"(MATCH_MP_TAC o SPECL[`f:num->kexpr option`;`g:kname->klevel list->kexpr option`;`b:num`;`n:num`]) THEN
        FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
      SUBGOAL_THEN `source_eraseFVarTys(source_replaceFVars f(source_replaceApps g b n right))=
        source_eraseFVarTys(source_replaceFVars f right)` ASSUME_TAC THENL
       [USE_THEN "right_ih"(MATCH_MP_TAC o SPECL[`f:num->kexpr option`;`g:kname->klevel list->kexpr option`;`b:num`;`n:num`]) THEN
        FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
      REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_ERASE_FVAR_TYS] THEN
      REWRITE_TAC[GSYM SOURCE_ERASE_FVAR_TYS] THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_REPLACE_FVARS;SOURCE_ERASE_FVAR_TYS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_REPLACE_FVARS;SOURCE_ERASE_FVAR_TYS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_REPLACE_FVARS;SOURCE_ERASE_FVAR_TYS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_APPS];
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_REPLACE_FVARS;SOURCE_ERASE_FVAR_TYS] THEN MESON_TAC[]]);;
let source_restored_application_replacement_theorems=["SOURCE_RESTORED_REPLACE_APPS",SOURCE_RESTORED_REPLACE_APPS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESTORED APPLICATION REPLACEMENT VERIFIED] %s\n%!" name)source_restored_application_replacement_theorems;;
