(* Return-index values of the actual group crest use the same computed
   parameter/member image frame as its constructor field telescope. *)
open Con_leche;;
open Source_frame_crest_spine;;
open Source_frame_crest_reading;;
open Source_group_crest;;
open Source_group_return_head;;
open Source_group_replacement;;
open Source_group_image_frame;;
open Source_key_frame_reading;;
open Source_crest_level_parameters;;
open Source_universe_telescope;;
open Source_free_replacement_results;;
open Source_ctor_result_levels;;
let SOURCE_FRAME_CREST_RESULTS = prove
 (`!names ks us ds grp hi cty canon nf fs body m ty S cval env phi d target base xs.
   source_nameNodup ks /\ LENGTH us=LENGTH ks /\ source_closedWithParams ks cty /\
   (!c. MEM c(MAP FST grp) <=> MEM c names) /\
   source_nestCanonCrest names(MAP LParam ks)(LENGTH ds)cty=SOME canon /\
   ~source_nestOcc names 0 0 canon /\ ALL(\h. source_bvarBound h=0)ds /\
   source_stripPis nf canon=SOME(fs,body) /\
   getAppFn body=EFVar(LENGTH ds+m)ty /\ m<LENGTH names /\ LENGTH(xs:V list)=nf ==>
   ?crest. source_nestCrest(MAP FST grp)us ds(source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp)
     (source_instantiateLevels ks us cty)=SOME crest /\
    MAP(\a. interp S cval env a phi(source_consValues xs target))(source_readCtorResults d nf crest)=
    MAP(\a. interp S cval env a(Level_substFn phi ks us)
      (source_consValues xs(source_keyImageFrame S cval env phi d target
        (APPEND ds(source_reorderedHoles names(MAP FST grp)(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)))base)))
      (source_readCtorResults(LENGTH ds+LENGTH names)nf canon)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `source_replaceFVars(source_nestKeyMap ds(source_reorderedHoles names(MAP FST grp)
    (source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp)))(source_instantiateLevels ks us canon)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_CREST_SYNTAX THEN
    ASM_REWRITE_TAC[LENGTH_MAP;SOURCE_ENUMERATED_GROUP_HOLES_SHAPE;LE_REFL;ALL_APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\h. source_bvarBound h=0)(APPEND ds(source_reorderedHoles names(MAP FST grp)
    (source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ALL_APPEND] THEN MATCH_MP_TAC SOURCE_REORDERED_HOLES_ALL THEN
    ASM_REWRITE_TAC[LENGTH_MAP;SOURCE_ENUMERATED_GROUP_HOLES_SHAPE;LE_REFL];ALL_TAC] THEN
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
    `source_nestKeyMap ds(source_reorderedHoles names(MAP FST grp)(source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp))`;
    `LENGTH(ds:kexpr list)+LENGTH(names:kname list)`;`d:num`;
    `source_keyImageFrame S cval env phi d target(APPEND ds(source_reorderedHoles names(MAP FST grp)
      (source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp)))base`;
    `target:num->V`;`xs:V list`]SOURCE_FREE_REPLACEMENT_CTOR_RESULTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_LEVELS_STRIP_PIS THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `LENGTH(ds:kexpr list)+LENGTH(names:kname list)=
        LENGTH(APPEND ds(source_reorderedHoles names(MAP FST grp)
          (source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp)))` SUBST1_TAC THENL
       [REWRITE_TAC[LENGTH_APPEND;SOURCE_REORDERED_HOLES;LENGTH_MAP];ALL_TAC] THEN
      MATCH_MP_TAC SOURCE_KEY_MAP_FREE_IMAGES THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_GROUP_RETURN_HEAD_NO_ARGS THEN
      MAP_EVERY EXISTS_TAC[`m:num`;`ty:kexpr`] THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SOURCE_CTOR_RESULT_VALUES_LEVELS THEN
  MAP_EVERY EXISTS_TAC[`fs:kexpr list`;`body:kexpr`] THEN ASM_REWRITE_TAC[]);;
let source_frame_crest_results_theorems=["SOURCE_FRAME_CREST_RESULTS",SOURCE_FRAME_CREST_RESULTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FRAME CREST RESULTS VERIFIED] %s\n%!" name)source_frame_crest_results_theorems;;
