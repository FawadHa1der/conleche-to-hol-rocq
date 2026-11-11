(* Both actual crest replacement stages expose a bounded intermediate
   syntax tree and the exact appended binding lookup. *)
open Con_leche;;
open Source_syntax;;
open Source_bulk_syntax;;
open Source_nest_context;;
open Source_known_variables;;
open Source_crest_parameters;;
open Source_crest_apps;;
let SOURCE_KEY_MAP_APPEND = prove
 (`!ds holes i. source_nestKeyMap ds holes i=source_nthOption(APPEND ds holes)i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_KEY_MAP] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[SOURCE_NTH_OPTION_APPEND_LEFT];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(ds:kexpr list)<=i` ASSUME_TAC THENL [ASM_MESON_TAC[NOT_LT];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_NTH_OPTION;LENGTH_APPEND;SOURCE_BULK_SUB_LT;EL_APPEND]);;
let SOURCE_CREST_INTERMEDIATE = prove
 (`!names us ds holes cty crest. LENGTH names=LENGTH holes /\
   source_fvarRange cty<=LENGTH(APPEND ds holes) /\ source_bvarBound cty=0 /\
   source_nestCrest names us ds holes cty=SOME crest ==>
   ?middle. source_fvarRange middle<=LENGTH(APPEND ds holes) /\ source_bvarBound middle=0 /\
    crest=source_replaceFVars(source_nestKeyMap ds holes)middle`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CREST_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `opened:kexpr` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_fvarRange opened<=LENGTH(APPEND(ds:kexpr list)holes) /\ source_bvarBound opened=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INST_PIS_SCOPED THEN
    MAP_EVERY EXISTS_TAC[`source_nestPhs(LENGTH(ds:kexpr list))`;`cty:kexpr`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_PHS_SCOPED THEN REWRITE_TAC[LENGTH_APPEND;LE_ADD];ALL_TAC] THEN
  EXISTS_TAC `source_replaceApps(source_nestCanonSub names us(LENGTH(ds:kexpr list)))0(LENGTH ds)opened` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_REPLACE_APPS_RANGE THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`LENGTH(ds:kexpr list)`;
      `c:kname`;`us':klevel list`;`h:kexpr`] SOURCE_CANON_SUB_BOUNDS) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN MESON_TAC[];
    MP_TAC(SPECL[`opened:kexpr`;`source_nestCanonSub names us(LENGTH(ds:kexpr list))`;`0`;`LENGTH(ds:kexpr list)`;`0`]
      SOURCE_REPLACE_APPS_BOUND) THEN ASM_REWRITE_TAC[LE_REFL;LE] THEN
    DISCH_THEN MATCH_MP_TAC THEN MESON_TAC[SOURCE_CANON_SUB_BOUNDS]]);;
let source_crest_opened_theorems = [
 "SOURCE_KEY_MAP_APPEND",SOURCE_KEY_MAP_APPEND;
 "SOURCE_CREST_INTERMEDIATE",SOURCE_CREST_INTERMEDIATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CREST OPENED VERIFIED] %s\n%!" name)source_crest_opened_theorems;;
