(* The exact canonical whole-application replacement commutes with level
   instantiation under the executed no-member-occurrence guard. *)
open Con_leche;;
open Source_canonical_level_holes;;
open Source_universe_telescope;;
open Source_universe_return_prefix;;
let SOURCE_CANON_REPLACE_LEVELS = prove
 (`!e names ks us np.
   MAP(uc_subst ks us)(MAP LParam ks)=us /\
   ~source_nestOcc names 0 0(source_replaceApps(source_nestCanonSub names(MAP LParam ks)np)0 np e) ==>
   source_replaceApps(source_nestCanonSub names us np)0 np(source_instantiateLevels ks us e)=
   source_instantiateLevels ks us(source_replaceApps(source_nestCanonSub names(MAP LParam ks)np)0 np e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_INSTANTIATELEVELS];
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_INSTANTIATELEVELS];
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_INSTANTIATELEVELS];
    MAP_EVERY X_GEN_TAC[`c:kname`;`ls:klevel list`] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL[`EConst c ls`;`names:kname list`;`ks:kname list`;`us:klevel list`;`np:num`]
      SOURCE_CANON_APP_HOLE_LEVELS) THEN
    ASM_REWRITE_TAC[SOURCE_INSTANTIATELEVELS] THEN DISCH_TAC THEN
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)
      (ISPEC `source_appHole(source_nestCanonSub names(MAP LParam ks)np)0 np(EConst c ls)`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_INSTANTIATELEVELS;SOURCE_REPLACE_APPS] THEN
    ASM_MESON_TAC[SOURCE_CANON_APP_HOLE_LEVEL_FIXED];
    MAP_EVERY X_GEN_TAC[`a:kexpr`;`b:kexpr`] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL[`EApp a b`;`names:kname list`;`ks:kname list`;`us:klevel list`;`np:num`]
      SOURCE_CANON_APP_HOLE_LEVELS) THEN
    ASM_REWRITE_TAC[SOURCE_INSTANTIATELEVELS] THEN DISCH_TAC THEN
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)
      (ISPEC `source_appHole(source_nestCanonSub names(MAP LParam ks)np)0 np(EApp a b)`(cases "option")) THENL
     [UNDISCH_TAC `~source_nestOcc names 0 0(source_replaceApps(source_nestCanonSub names(MAP LParam ks)np)0 np(EApp a b))` THEN
      ASM_REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_NEST_OCC;DE_MORGAN_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[SOURCE_INSTANTIATELEVELS;SOURCE_REPLACE_APPS] THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[SOURCE_INSTANTIATELEVELS;SOURCE_REPLACE_APPS] THEN
      ASM_MESON_TAC[SOURCE_CANON_APP_HOLE_LEVEL_FIXED]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_NEST_OCC;SOURCE_INSTANTIATELEVELS;DE_MORGAN_THM] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_NEST_OCC;SOURCE_INSTANTIATELEVELS;DE_MORGAN_THM] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_NEST_OCC;SOURCE_INSTANTIATELEVELS;DE_MORGAN_THM] THEN ASM_MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_INSTANTIATELEVELS];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_NEST_OCC;SOURCE_INSTANTIATELEVELS] THEN ASM_MESON_TAC[]]);;
let SOURCE_CANON_CREST_LEVELS = prove
 (`!names ks us np cty canon.
   MAP(uc_subst ks us)(MAP LParam ks)=us /\
   source_nestCanonCrest names(MAP LParam ks)np cty=SOME canon /\
   ~source_nestOcc names 0 0 canon ==>
   source_nestCanonCrest names us np(source_instantiateLevels ks us cty)=
    SOME(source_instantiateLevels ks us canon)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CANON_CREST;SOURCE_OPTION_MAP_SOME] THEN
  STRIP_TAC THEN EXISTS_TAC `source_instantiateLevels ks us a` THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`source_nestPhs np`;`cty:kexpr`;`a:kexpr`;`ks:kname list`;`us:klevel list`]
      SOURCE_LEVELS_INST_PIS) THEN ASM_REWRITE_TAC[SOURCE_LEVELS_NEST_PHS];
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC SOURCE_CANON_REPLACE_LEVELS THEN
    ASM_MESON_TAC[]]);;
let source_canonical_level_replacement_theorems=[
 "SOURCE_CANON_REPLACE_LEVELS",SOURCE_CANON_REPLACE_LEVELS;
 "SOURCE_CANON_CREST_LEVELS",SOURCE_CANON_CREST_LEVELS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CANONICAL LEVEL REPLACEMENT VERIFIED] %s\n%!" name)source_canonical_level_replacement_theorems;;
