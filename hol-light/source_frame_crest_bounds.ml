(* Actual frame constructor fields read the stored canonical fields under
   the exact simultaneous parameter/hole image frame and universe map. *)
open Con_leche;;
open Source_frame_crest_reading;;
open Source_group_replacement;;
open Source_group_crest;;
open Source_key_frame_reading;;
open Source_crest_level_parameters;;
open Source_universe_telescope;;
open Source_free_replacement_spine;;
open Source_ctor_field_levels;;
open Source_projection_run;;
open Source_free_replacement_bounds;;
open Source_field_bounds_transport;;
let SOURCE_FRAME_CREST_BOUNDS = prove
 (`!names gnames ks us ds holes cty canon nf fs body S cval env phi d target base w.
   source_nameNodup ks /\ LENGTH us=LENGTH ks /\ source_closedWithParams ks cty /\
   (!c. MEM c gnames <=> MEM c names) /\ LENGTH gnames<=LENGTH holes /\
   source_nestCanonCrest names(MAP LParam ks)(LENGTH ds)cty=SOME canon /\
   ~source_nestOcc names 0 0 canon /\ ALL(\h. source_bvarBound h=0)(APPEND ds holes) /\
   source_stripPis nf canon=SOME(fs,body) ==>
   ?crest. source_nestCrest gnames us ds holes(source_instantiateLevels ks us cty)=SOME crest /\
    (source_fieldBounds S cval env phi target w(source_readCtorFields d nf crest) <=>
     source_fieldBounds S cval env(Level_substFn phi ks us)
      (source_keyImageFrame S cval env phi d target
       (APPEND ds(source_reorderedHoles names gnames holes))base)
      w(source_readCtorFields(LENGTH ds+LENGTH names)nf canon))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `source_replaceFVars(source_nestKeyMap ds(source_reorderedHoles names gnames holes))
    (source_instantiateLevels ks us canon)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_CREST_SYNTAX THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\h. source_bvarBound h=0)(APPEND ds(source_reorderedHoles names gnames holes))`
    ASSUME_TAC THENL
   [UNDISCH_TAC `ALL(\h. source_bvarBound h=0)(APPEND ds holes)` THEN
    REWRITE_TAC[ALL_APPEND] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_REORDERED_HOLES_ALL THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange canon<=LENGTH(ds:kexpr list)+LENGTH(names:kname list) /\
    source_bvarBound canon=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CANONICAL_CREST_BOUNDS THEN
    MAP_EVERY EXISTS_TAC[`MAP LParam ks`;`cty:kexpr`] THEN
    ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  SUBGOAL_THEN `source_exprParams ks canon` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CANON_CREST_EXPR_PARAMS THEN
    MAP_EVERY EXISTS_TAC[`names:kname list`;`MAP LParam ks`;`LENGTH(ds:kexpr list)`;`cty:kexpr`] THEN
    ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  MP_TAC(SPECL[`source_instantiateLevels ks us canon`;`nf:num`;
    `MAP(source_instantiateLevels ks us)fs`;`source_instantiateLevels ks us body`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `source_nestKeyMap ds(source_reorderedHoles names gnames holes)`;
    `LENGTH(ds:kexpr list)+LENGTH(names:kname list)`;`d:num`;
    `source_keyImageFrame S cval env phi d target(APPEND ds(source_reorderedHoles names gnames holes))base`;
    `target:num->V`;`w:num`] SOURCE_FREE_REPLACEMENT_CTOR_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_LEVELS_STRIP_PIS THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `LENGTH(ds:kexpr list)+LENGTH(names:kname list)=
        LENGTH(APPEND ds(source_reorderedHoles names gnames holes))` SUBST1_TAC THENL
       [REWRITE_TAC[LENGTH_APPEND;SOURCE_REORDERED_HOLES;LENGTH_MAP];ALL_TAC] THEN
      MATCH_MP_TAC SOURCE_KEY_MAP_FREE_IMAGES THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SOURCE_CTOR_BOUNDS_LEVELS THEN
    MAP_EVERY EXISTS_TAC[`fs:kexpr list`;`body:kexpr`] THEN ASM_REWRITE_TAC[]]);;
let source_frame_crest_bounds_theorems=["SOURCE_FRAME_CREST_BOUNDS",SOURCE_FRAME_CREST_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FRAME CREST BOUNDS VERIFIED] %s\n%!" name)source_frame_crest_bounds_theorems;;
