(* Canonical parameter matching ignores free-variable annotations. Erasure
   therefore commutes with the exact source member-hole replacement. *)
open Con_leche;;
open Source_crest_key_erasure;;
let SOURCE_PH_APP_ERASE = prove
 (`!n b e. source_phApp b(source_eraseFVarTys e)n=source_phApp b e n`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_PH_APP];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_PH_APP] THEN
  STRUCT_CASES_TAC(ISPEC `a1:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_REPLACE_FVARS] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[GSYM SOURCE_ERASE_FVAR_TYS]);;
let SOURCE_APP_HOLE_ERASE = prove
 (`!f b n e. source_appHole f b n(source_eraseFVarTys e)=source_appHole f b n e`,
  REWRITE_TAC[SOURCE_APP_HOLE;SOURCE_PH_APP_ERASE]);;
let SOURCE_ERASE_OPTION_FIXED = prove
 (`!opt e. (!h. opt=SOME h ==> source_eraseFVarTys h=h) ==>
   source_eraseFVarTys(match opt with SOME h -> h | NONE -> e)=
   (match opt with SOME h -> h | NONE -> source_eraseFVarTys e)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `opt:kexpr option`(cases "option")) THEN
  REWRITE_TAC[distinctness "option";injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_ERASE_REPLACE_APPS = prove
 (`!e f b n. (!c us h. f c us=SOME h ==> source_eraseFVarTys h=h) ==>
   source_eraseFVarTys(source_replaceApps f b n e)=source_replaceApps f b n(source_eraseFVarTys e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_REPLACE_APPS];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_REPLACE_APPS];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_REPLACE_APPS];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_REPLACE_APPS] THEN
    REWRITE_TAC[GSYM SOURCE_ERASE_FVAR_TYS] THEN
    SUBGOAL_THEN `!h. source_appHole f b n(EConst a0 a1)=SOME h ==> source_eraseFVarTys h=h`
      ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_APP_HOLE_ORIGIN];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_ERASE_OPTION_FIXED;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS];
    MAP_EVERY X_GEN_TAC[`a:kexpr`;`x:kexpr`] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_REPLACE_APPS] THEN
    REWRITE_TAC[GSYM SOURCE_ERASE_FVAR_TYS] THEN
    SUBGOAL_THEN `source_appHole f b n(EApp(source_eraseFVarTys a)(source_eraseFVarTys x))=source_appHole f b n(EApp a x)`
      ASSUME_TAC THENL
     [MP_TAC(SPECL[`f:kname->klevel list->kexpr option`;`b:num`;`n:num`;`EApp a x`]SOURCE_APP_HOLE_ERASE) THEN
      REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN REWRITE_TAC[GSYM SOURCE_ERASE_FVAR_TYS];ALL_TAC] THEN
    SUBGOAL_THEN `!h. source_appHole f b n(EApp a x)=SOME h ==> source_eraseFVarTys h=h`
      ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_APP_HOLE_ORIGIN];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_ERASE_OPTION_FIXED] THEN
    SUBGOAL_THEN `source_eraseFVarTys(source_replaceApps f b n a)=source_replaceApps f b n(source_eraseFVarTys a) /\
      source_eraseFVarTys(source_replaceApps f b n x)=source_replaceApps f b n(source_eraseFVarTys x)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN REWRITE_TAC[GSYM SOURCE_ERASE_FVAR_TYS] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_REPLACE_APPS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_REPLACE_APPS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_REPLACE_APPS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_REPLACE_APPS];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_REPLACE_APPS] THEN MESON_TAC[]]);;
let SOURCE_ERASE_CANON_APPS = prove
 (`!e names us np. source_eraseFVarTys(source_replaceApps(source_nestCanonSub names us np)0 np e)=
   source_replaceApps(source_nestCanonSub names us np)0 np(source_eraseFVarTys e)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_ERASE_REPLACE_APPS THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CANON_SUB] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS]);;
let SOURCE_CREST_ERASED_CANONICAL = prove
 (`!names us ds holes cty crest. source_boundVariables(APPEND ds holes) /\
   source_nestCrest names us ds holes cty=SOME crest ==>
   ?opened. source_instPisWith(source_nestPhs(LENGTH ds))cty=SOME opened /\
     source_eraseFVarTys crest=source_replaceApps(source_nestCanonSub names us(LENGTH ds))0(LENGTH ds)
       (source_eraseFVarTys opened)`,
  REWRITE_TAC[GSYM SOURCE_ERASE_CANON_APPS] THEN MESON_TAC[SOURCE_CREST_ERASED_INTERMEDIATE]);;
let source_crest_canonical_erasure_theorems=[
 "SOURCE_PH_APP_ERASE",SOURCE_PH_APP_ERASE;
 "SOURCE_APP_HOLE_ERASE",SOURCE_APP_HOLE_ERASE;
 "SOURCE_ERASE_OPTION_FIXED",SOURCE_ERASE_OPTION_FIXED;
 "SOURCE_ERASE_REPLACE_APPS",SOURCE_ERASE_REPLACE_APPS;
 "SOURCE_ERASE_CANON_APPS",SOURCE_ERASE_CANON_APPS;
 "SOURCE_CREST_ERASED_CANONICAL",SOURCE_CREST_ERASED_CANONICAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CREST CANONICAL ERASURE VERIFIED] %s\n%!" name)source_crest_canonical_erasure_theorems;;
