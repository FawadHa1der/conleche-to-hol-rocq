(* The actual crest for any ordering of the stored member group is the
   stored canonical crest with exactly the reindexed frame images. *)
open Con_leche;;
open Source_group_replacement;;
open Source_key_frame_reading;;
open Source_crest_apps;;
let SOURCE_CANONICAL_CREST_BOUNDS = prove
 (`!names us np cty canon.
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_nestCanonCrest names us np cty=SOME canon ==>
   source_fvarRange canon<=np+LENGTH names /\ source_bvarBound canon=0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CANON_CREST;SOURCE_OPTION_MAP_SOME] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(a:kexpr)<=np /\ source_bvarBound a=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INST_PIS_SCOPED THEN MAP_EVERY EXISTS_TAC[`source_nestPhs np`;`cty:kexpr`] THEN
    ASM_REWRITE_TAC[LE_0] THEN MATCH_MP_TAC SOURCE_PHS_SCOPED THEN REWRITE_TAC[LE_REFL];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_REPLACE_APPS_RANGE THEN
    ASM_MESON_TAC[SOURCE_CANON_SUB_BOUNDS;LE_TRANS;LE_ADD];
    MP_TAC(SPECL[`a:kexpr`;`source_nestCanonSub names us np`;`0`;`np:num`;`0`]SOURCE_REPLACE_APPS_BOUND) THEN
    ASM_REWRITE_TAC[LE_0;LE_REFL] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[SOURCE_CANON_SUB_BOUNDS];REWRITE_TAC[LE]]]);;
let SOURCE_GROUP_CREST = prove
 (`!names gnames ds holes us cty canon.
   (!c. MEM c gnames <=> MEM c names) /\ LENGTH gnames<=LENGTH holes /\
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_nestCanonCrest names us(LENGTH ds)cty=SOME canon ==>
   source_nestCrest gnames us ds holes cty=
    SOME(source_replaceFVars(source_nestKeyMap ds(source_reorderedHoles names gnames holes))canon)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CANON_CREST;SOURCE_OPTION_MAP_SOME] THEN
  STRIP_TAC THEN REWRITE_TAC[SOURCE_NEST_CREST;SOURCE_NEST_CANON_CREST] THEN
  ASM_REWRITE_TAC[SOURCE_OPTION_MAP;injectivity "option"] THEN
  MATCH_MP_TAC SOURCE_GROUP_REPLACEMENT THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`source_nestPhs(LENGTH(ds:kexpr list))`;`cty:kexpr`;`a:kexpr`;`LENGTH(ds:kexpr list)`]
    SOURCE_INST_PIS_SCOPED) THEN
  ASM_REWRITE_TAC[LE_0] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SOURCE_PHS_SCOPED THEN REWRITE_TAC[LE_REFL];MESON_TAC[]]);;
let SOURCE_GROUP_CREST_READING = prove
 (`!names gnames ds holes us cty canon S cval env phi d target base.
   (!c. MEM c gnames <=> MEM c names) /\ LENGTH gnames<=LENGTH holes /\
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_nestCanonCrest names us(LENGTH ds)cty=SOME canon /\
   ALL(\h. source_bvarBound h=0)(APPEND ds holes) ==>
   ?crest. source_nestCrest gnames us ds holes cty=SOME crest /\
    interp S cval env(source_readAt d crest)phi target=
    interp S cval env(source_readAt(LENGTH ds+LENGTH names)canon)phi
     (source_keyImageFrame S cval env phi d target
       (APPEND ds(source_reorderedHoles names gnames holes))base)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ALL(\h. source_bvarBound h=0)(APPEND ds holes)` THEN
  REWRITE_TAC[ALL_APPEND] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ALL(\h. source_bvarBound h=0)(APPEND ds(source_reorderedHoles names gnames holes))`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ALL_APPEND] THEN
    MATCH_MP_TAC SOURCE_REORDERED_HOLES_ALL THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`LENGTH(ds:kexpr list)`;`cty:kexpr`;`canon:kexpr`]
    SOURCE_CANONICAL_CREST_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `source_replaceFVars(source_nestKeyMap ds(source_reorderedHoles names gnames holes))canon` THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_GROUP_CREST THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(ds:kexpr list)+LENGTH(names:kname list)=
    LENGTH(APPEND ds(source_reorderedHoles names gnames holes))` SUBST1_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND;SOURCE_REORDERED_HOLES;LENGTH_MAP];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_KEY_MAP_READ_AT THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;SOURCE_REORDERED_HOLES;LENGTH_MAP]);;
let source_group_crest_theorems=[
 "SOURCE_CANONICAL_CREST_BOUNDS",SOURCE_CANONICAL_CREST_BOUNDS;
 "SOURCE_GROUP_CREST",SOURCE_GROUP_CREST;
 "SOURCE_GROUP_CREST_READING",SOURCE_GROUP_CREST_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GROUP CREST VERIFIED] %s\n%!" name)source_group_crest_theorems;;
