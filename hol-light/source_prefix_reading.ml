(* The exact source prefix matcher reads the original free-variable prefix
   under every subsequently opened binder stack. *)
open Con_leche;;
open Source_crest_app_reading;;
open Source_ctor_return;;
let SOURCE_PH_APP_READING = prove
 (`!n b e c us S cval env phi rho d xs. source_phApp b e n=SOME(c,us) ==>
   interp S cval env(source_closeN d(LENGTH xs)e)phi(source_consValues xs rho)=
   spine_apps S(interp S cval env(EConst c us)phi rho)
     (list_of_seq(\i. rho(d-1-(b+i)))n)`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_PH_APP;distinctness "option";injectivity "option";PAIR_EQ] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_CLOSEN;interp;list_of_seq;spine_apps];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PH_APP;distinctness "option"] THEN
  STRUCT_CASES_TAC(ISPEC `a1:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[distinctness "option"] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_CLOSEN;interp;SOURCE_CONS_VALUES_OUTER;list_of_seq;SPINE_APPS_APPEND;spine_apps]);;
let SOURCE_CANONICAL_APP_HOLE_READING = prove
 (`!names us np e h S cval env phi rho d xs.
   (!c m. source_findIndex c names=SOME m ==>
      spine_apps S(interp S cval env(EConst c us)phi rho)
       (list_of_seq(\i. rho(d-1-i))np)=rho(d-1-(np+m))) /\
   source_appHole(source_nestCanonSub names us np)0 np e=SOME h ==>
   interp S cval env(source_closeN d(LENGTH xs)h)phi(source_consValues xs rho)=
    interp S cval env(source_closeN d(LENGTH xs)e)phi(source_consValues xs rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_APP_HOLE;SOURCE_OPTION_BIND_SOME] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `q:kname#klevel list` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `source_nestCanonSub names us np(FST(q:kname#klevel list))(SND q)=SOME h` THEN
  REWRITE_TAC[SOURCE_NEST_CANON_SUB] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_phApp 0 e np=SOME(FST(q:kname#klevel list),us)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PAIR];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_CLOSEN;interp;SOURCE_CONS_VALUES_OUTER] THEN
  MP_TAC(SPECL[`np:num`;`0`;`e:kexpr`;`FST(q:kname#klevel list)`;`us:klevel list`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`d:num`;`xs:V list`]SOURCE_PH_APP_READING) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[]);;
let SOURCE_CANONICAL_APPS_READING = prove
 (`!names us np e S cval env phi rho d.
   (!c m. source_findIndex c names=SOME m ==>
      spine_apps S(interp S cval env(EConst c us)phi rho)
       (list_of_seq(\i. rho(d-1-i))np)=rho(d-1-(np+m))) ==>
   !xs. interp S cval env(source_closeN d(LENGTH xs)
    (source_replaceApps(source_nestCanonSub names us np)0 np e))phi(source_consValues xs rho)=
    interp S cval env(source_closeN d(LENGTH xs)e)phi(source_consValues xs rho)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_REPLACE_APPS_READING THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_CANONICAL_APP_HOLE_READING THEN
  MAP_EVERY EXISTS_TAC[`names:kname list`;`us:klevel list`;`np:num`] THEN ASM_REWRITE_TAC[]);;
let source_prefix_reading_theorems=[
 "SOURCE_PH_APP_READING",SOURCE_PH_APP_READING;
 "SOURCE_CANONICAL_APP_HOLE_READING",SOURCE_CANONICAL_APP_HOLE_READING;
 "SOURCE_CANONICAL_APPS_READING",SOURCE_CANONICAL_APPS_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PREFIX READING VERIFIED] %s\n%!" name)source_prefix_reading_theorems;;
