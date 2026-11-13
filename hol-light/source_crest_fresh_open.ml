(* Canonical member-hole replacement commutes with opening a fresh field.
   The proof uses the exact source prefix matcher and substitution. *)
open Con_leche;;
open Source_parameter_prefix_open;;
let SOURCE_FVAR_OPTION_OPEN = prove
 (`!opt e v A k. (!h. opt=SOME h ==> ?i ty. h=EFVar i ty) ==>
   source_inst1(EFVar v A)k(match opt with SOME h -> h | NONE -> e)=
   (match opt with SOME h -> h | NONE -> source_inst1(EFVar v A)k e)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `opt:kexpr option`(cases "option")) THEN
  REWRITE_TAC[distinctness "option";injectivity "option"] THEN
  MESON_TAC[SOURCE_INST1]);;
let SOURCE_REPLACE_APPS_FRESH_OPEN = prove
 (`!e f b n v A k. b+n<=v /\ (!c us h. f c us=SOME h ==> ?i ty. h=EFVar i ty) ==>
   source_replaceApps f b n(source_inst1(EFVar v A)k e)=
   source_inst1(EFVar v A)k(source_replaceApps f b n e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INST1;SOURCE_REPLACE_APPS] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_REPLACE_APPS]);
    REWRITE_TAC[SOURCE_INST1;SOURCE_REPLACE_APPS];
    REWRITE_TAC[SOURCE_INST1;SOURCE_REPLACE_APPS];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_INST1;SOURCE_REPLACE_APPS] THEN
    SUBGOAL_THEN `!h. source_appHole f b n(EConst a0 a1)=SOME h ==> ?i ty. h=EFVar i ty`
      ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_APP_HOLE_ORIGIN];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_FVAR_OPTION_OPEN;SOURCE_INST1];
    MAP_EVERY X_GEN_TAC[`a:kexpr`;`x:kexpr`] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[SOURCE_INST1;SOURCE_REPLACE_APPS] THEN
    SUBGOAL_THEN `source_appHole f b n(EApp(source_inst1(EFVar v A)k a)(source_inst1(EFVar v A)k x))=
      source_appHole f b n(EApp a x)` ASSUME_TAC THENL
     [MP_TAC(SPECL[`f:kname->klevel list->kexpr option`;`b:num`;`n:num`;`v:num`;`A:kexpr`;`k:num`;`EApp a x`]
       SOURCE_APP_HOLE_FRESH_OPEN) THEN ASM_REWRITE_TAC[SOURCE_INST1];ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!h. source_appHole f b n(EApp a x)=SOME h ==> ?i ty. h=EFVar i ty`
      ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_APP_HOLE_ORIGIN];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_FVAR_OPTION_OPEN] THEN
    SUBGOAL_THEN `source_replaceApps f b n(source_inst1(EFVar v A)k a)=source_inst1(EFVar v A)k(source_replaceApps f b n a) /\
      source_replaceApps f b n(source_inst1(EFVar v A)k x)=source_inst1(EFVar v A)k(source_replaceApps f b n x)`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ASM_REWRITE_TAC[SOURCE_INST1]];
    REWRITE_TAC[SOURCE_INST1;SOURCE_REPLACE_APPS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_INST1;SOURCE_REPLACE_APPS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_INST1;SOURCE_REPLACE_APPS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_INST1;SOURCE_REPLACE_APPS];
    REWRITE_TAC[SOURCE_INST1;SOURCE_REPLACE_APPS] THEN MESON_TAC[]]);;
let SOURCE_CANON_APPS_FRESH_OPEN = prove
 (`!e names us np v A k. np<=v ==>
   source_replaceApps(source_nestCanonSub names us np)0 np(source_inst1(EFVar v A)k e)=
   source_inst1(EFVar v A)k(source_replaceApps(source_nestCanonSub names us np)0 np e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_REPLACE_APPS_FRESH_OPEN THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_NEST_CANON_SUB] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[distinctness "option";SOURCE_OPTION_MAP_SOME] THEN MESON_TAC[]);;
let source_crest_fresh_open_theorems=[
 "SOURCE_FVAR_OPTION_OPEN",SOURCE_FVAR_OPTION_OPEN;
 "SOURCE_REPLACE_APPS_FRESH_OPEN",SOURCE_REPLACE_APPS_FRESH_OPEN;
 "SOURCE_CANON_APPS_FRESH_OPEN",SOURCE_CANON_APPS_FRESH_OPEN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CREST FRESH OPEN VERIFIED] %s\n%!" name)source_crest_fresh_open_theorems;;
