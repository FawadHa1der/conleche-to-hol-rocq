(* Canonical replacement removes only the matched parameter prefix from the
   result head. Each remaining index keeps its exact interpreted value. *)
open Con_leche;;
open Source_canonical_return_head;;
open Source_prefix_reading;;
open Source_closed_field_telescope;;
let SOURCE_READ_CTOR_RESULT_MK_PIS = prove
 (`!fs d body. source_readCtorResults d(LENGTH fs)(source_mkPis fs body)=
   MAP(source_closeN d(LENGTH fs))(getAppArgs body)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL[`d:num`;`LENGTH(fs:kexpr list)`;`source_mkPis fs body`;
   `source_closedFields d 0 fs`;`source_closeN d(LENGTH(fs:kexpr list))body`]SOURCE_READ_CTOR_EXACT) THEN
  REWRITE_TAC[SOURCE_CLOSED_FIELDS_LENGTH;SOURCE_READ_AT;SOURCE_CLOSE_MK_PIS;ADD_CLAUSES;SOURCE_CLOSE_APP_ARGS] THEN
  MESON_TAC[]);;
let SOURCE_CANONICAL_RETURN_ARGUMENTS = prove
 (`!e np c us names m. source_returnPrefix np e=SOME(c,us) /\ source_findIndex c names=SOME m ==>
   getAppArgs(source_replaceApps(source_nestCanonSub names us np)0 np e)=
    MAP(source_replaceApps(source_nestCanonSub names us np)0 np)(source_drop np(getAppArgs e))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`e:kexpr`;`np:num`;`c:kname`;`us:klevel list`;`names:kname list`;`m:num`]
   SOURCE_CANONICAL_RETURN_REPLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SOURCE_MKAPPN_ARGS;getAppArgs;APPEND]);;
let SOURCE_CANONICAL_RETURN_VALUES = prove
 (`!e np c us names m S cval env phi rho d xs.
   source_returnPrefix np e=SOME(c,us) /\ source_findIndex c names=SOME m /\
   (!name i. source_findIndex name names=SOME i ==>
    spine_apps S(interp S cval env(EConst name us)phi rho)
     (list_of_seq(\j. rho(d-1-j))np)=rho(d-1-(np+i))) ==>
   MAP(\a. interp S cval env(source_closeN d(LENGTH xs)a)phi(source_consValues xs rho))
     (getAppArgs(source_replaceApps(source_nestCanonSub names us np)0 np e))=
   MAP(\a. interp S cval env(source_closeN d(LENGTH xs)a)phi(source_consValues xs rho))
     (source_drop np(getAppArgs e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `getAppArgs(source_replaceApps(source_nestCanonSub names us np)0 np e)=
    MAP(source_replaceApps(source_nestCanonSub names us np)0 np)(source_drop np(getAppArgs e))` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_CANONICAL_RETURN_ARGUMENTS THEN MAP_EVERY EXISTS_TAC[`c:kname`;`m:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[GSYM MAP_o;o_DEF] THEN MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN
  MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`np:num`;`a:kexpr`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`d:num`]SOURCE_CANONICAL_APPS_READING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_ACCEPT_TAC o SPEC `xs:V list`));;
let source_canonical_index_values_theorems=[
 "SOURCE_READ_CTOR_RESULT_MK_PIS",SOURCE_READ_CTOR_RESULT_MK_PIS;
 "SOURCE_CANONICAL_RETURN_ARGUMENTS",SOURCE_CANONICAL_RETURN_ARGUMENTS;
 "SOURCE_CANONICAL_RETURN_VALUES",SOURCE_CANONICAL_RETURN_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CANONICAL INDEX VALUES VERIFIED] %s\n%!" name)source_canonical_index_values_theorems;;
