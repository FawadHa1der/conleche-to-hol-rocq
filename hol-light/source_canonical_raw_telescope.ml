(* Canonical member replacement cannot create a Pi binder. A stored
   successful canonical telescope therefore exposes the original raw
   parameter-specialized constructor telescope structurally. *)
open Con_leche;;
open Source_stored_canonical_telescope;;
open Source_crest_app_reading;;
let SOURCE_CANON_APP_HOLE_VALUE = prove
 (`!names us np b n e h. source_appHole(source_nestCanonSub names us np)b n e=SOME h ==>
   ?i. h=EFVar i(ESort LZero)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?c vs. source_nestCanonSub names us np c vs=SOME h` MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_APP_HOLE_ORIGIN];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_NEST_CANON_SUB] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:kname`(X_CHOOSE_THEN `vs:klevel list` MP_TAC)) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option";SOURCE_OPTION_MAP_SOME] THEN MESON_TAC[]);;
let SOURCE_CANON_REPLACE_FORALL = prove
 (`!e names us np b n A B.
   source_replaceApps(source_nestCanonSub names us np)b n e=EForall A B ==>
   ?a tail. e=EForall a tail /\
    source_replaceApps(source_nestCanonSub names us np)b n a=A /\
    source_replaceApps(source_nestCanonSub names us np)b n tail=B`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_REPLACE_APPS;distinctness "kexpr";injectivity "kexpr"] THENL
   [DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)
      (ISPEC `source_appHole(source_nestCanonSub names us np)b n(EConst a0 a1)`(cases "option")) THEN
    ASM_REWRITE_TAC[distinctness "kexpr"] THEN DISCH_TAC THEN
    MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`np:num`;`b:num`;`n:num`;`EConst a0 a1`;`h:kexpr`]
      SOURCE_CANON_APP_HOLE_VALUE) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[distinctness "kexpr"];
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)
      (ISPEC `source_appHole(source_nestCanonSub names us np)b n(EApp a0 a1)`(cases "option")) THEN
    ASM_REWRITE_TAC[distinctness "kexpr"] THEN DISCH_TAC THEN
    MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`np:num`;`b:num`;`n:num`;`EApp a0 a1`;`h:kexpr`]
      SOURCE_CANON_APP_HOLE_VALUE) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[distinctness "kexpr"];
    MESON_TAC[]]);;
let SOURCE_STRIP_CANON_REPLACE_INVERSE = prove
 (`!k e names us np b n fs body.
   source_stripPis k(source_replaceApps(source_nestCanonSub names us np)b n e)=SOME(fs,body) ==>
   ?raw tail. source_stripPis k e=SOME(raw,tail)`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_STRIP_PIS] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?A B. source_replaceApps(source_nestCanonSub names us np)b n e=EForall A B /\
    ?q. source_stripPis k B=SOME q` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_stripPis(SUC k)(source_replaceApps(source_nestCanonSub names us np)b n e)=SOME(fs,body)` THEN
    STRUCT_CASES_TAC(ISPEC `source_replaceApps(source_nestCanonSub names us np)b n e`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_STRIP_PIS;distinctness "option";SOURCE_OPTION_MAP_SOME] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`e:kexpr`;`names:kname list`;`us:klevel list`;`np:num`;`b:num`;`n:num`;`A:kexpr`;`B:kexpr`]
    SOURCE_CANON_REPLACE_FORALL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:kexpr`(X_CHOOSE_THEN `tail:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `?raw rest. source_stripPis k tail=SOME(raw,rest)` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC[`names:kname list`;`us:klevel list`;`np:num`;`b:num`;`n:num`;
      `FST(q:kexpr list#kexpr)`;`SND(q:kexpr list#kexpr)`] THEN ASM_REWRITE_TAC[PAIR];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`CONS(a:kexpr)raw`;`rest:kexpr`] THEN ASM_REWRITE_TAC[SOURCE_STRIP_PIS;SOURCE_OPTION_MAP;FST;SND]);;
let source_canonical_raw_telescope_theorems=[
 "SOURCE_CANON_APP_HOLE_VALUE",SOURCE_CANON_APP_HOLE_VALUE;
 "SOURCE_CANON_REPLACE_FORALL",SOURCE_CANON_REPLACE_FORALL;
 "SOURCE_STRIP_CANON_REPLACE_INVERSE",SOURCE_STRIP_CANON_REPLACE_INVERSE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CANONICAL RAW TELESCOPE VERIFIED] %s\n%!" name)source_canonical_raw_telescope_theorems;;
