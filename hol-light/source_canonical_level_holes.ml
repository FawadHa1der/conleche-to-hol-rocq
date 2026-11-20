(* Uniformity prevents a member at a different level vector from becoming
   a new canonical hit after level substitution. *)
open Con_leche;;
open Source_placeholder_levels;;
open Source_nonrecursive_syntax;;
let SOURCE_CANON_APP_HOLE_LEVELS = prove
 (`!e names ks us np.
   MAP(uc_subst ks us)(MAP LParam ks)=us /\
   ~source_nestOcc names 0 0(source_replaceApps(source_nestCanonSub names(MAP LParam ks)np)0 np e) ==>
   source_appHole(source_nestCanonSub names us np)0 np(source_instantiateLevels ks us e)=
   source_appHole(source_nestCanonSub names(MAP LParam ks)np)0 np e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_APP_HOLE;SOURCE_LEVELS_PH_APP_EXACT] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `q:kname#klevel list` ASSUME_TAC)
    (ISPEC `source_phApp 0 e np`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_OPTION_MAP;SOURCE_OPTION_BIND] THEN
  ASM_CASES_TAC `MEM(FST(q:kname#klevel list))names` THENL
   [ALL_TAC;ASM_SIMP_TAC[SOURCE_NEST_CANON_SUB;SOURCE_FIND_INDEX_ABSENT;SOURCE_OPTION_MAP] THEN
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[]] THEN
  SUBGOAL_THEN `SND(q:kname#klevel list)=MAP LParam ks` ASSUME_TAC THENL
   [ASM_CASES_TAC `SND(q:kname#klevel list)=MAP LParam ks` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `source_appHole(source_nestCanonSub names(MAP LParam ks)np)0 np e=NONE` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SOURCE_APP_HOLE;SOURCE_OPTION_BIND;SOURCE_NEST_CANON_SUB];ALL_TAC] THEN
    MP_TAC(SPECL[`np:num`;`0`;`e:kexpr`;`FST(q:kname#klevel list)`;`SND(q:kname#klevel list)`;
      `names:kname list`;`0`;`0`;`np:num`;`source_nestCanonSub names(MAP LParam ks)np`]
        SOURCE_UNREPLACED_MEMBER_HEAD) THEN
    ASM_REWRITE_TAC[PAIR;LE_REFL];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_NEST_CANON_SUB]);;
let SOURCE_CANON_SUB_LEVEL_FIXED = prove
 (`!names us np c ls h ks vs. source_nestCanonSub names us np c ls=SOME h ==>
   source_instantiateLevels ks vs h=h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CANON_SUB] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_INSTANTIATELEVELS;UC_SUBST]);;
let SOURCE_CANON_APP_HOLE_LEVEL_FIXED = prove
 (`!names us np b n e h ks vs.
   source_appHole(source_nestCanonSub names us np)b n e=SOME h ==>
   source_instantiateLevels ks vs h=h`,
  MESON_TAC[SOURCE_APP_HOLE_ORIGIN;SOURCE_CANON_SUB_LEVEL_FIXED]);;
let source_canonical_level_holes_theorems=[
 "SOURCE_CANON_APP_HOLE_LEVELS",SOURCE_CANON_APP_HOLE_LEVELS;
 "SOURCE_CANON_SUB_LEVEL_FIXED",SOURCE_CANON_SUB_LEVEL_FIXED;
 "SOURCE_CANON_APP_HOLE_LEVEL_FIXED",SOURCE_CANON_APP_HOLE_LEVEL_FIXED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CANONICAL LEVEL HOLES VERIFIED] %s\n%!" name)source_canonical_level_holes_theorems;;
