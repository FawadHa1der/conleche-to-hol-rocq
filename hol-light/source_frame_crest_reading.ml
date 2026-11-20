(* The pinned container substitution law: the actual frame crest at its
   levels and member order reads as the stored canonical crest under the
   simultaneously substituted parameter and hole valuation. *)
open Con_leche;;
open Source_group_crest;;
open Source_canonical_level_replacement;;
open Source_crest_level_parameters;;
open Source_universe_parameters;;
let SOURCE_FRAME_CREST_SYNTAX = prove
 (`!names gnames ks us ds holes cty canon.
   source_nameNodup ks /\ LENGTH us=LENGTH ks /\ source_closedWithParams ks cty /\
   (!c. MEM c gnames <=> MEM c names) /\ LENGTH gnames<=LENGTH holes /\
   source_nestCanonCrest names(MAP LParam ks)(LENGTH ds)cty=SOME canon /\
   ~source_nestOcc names 0 0 canon ==>
   source_nestCrest gnames us ds holes(source_instantiateLevels ks us cty)=
    SOME(source_replaceFVars(source_nestKeyMap ds(source_reorderedHoles names gnames holes))
      (source_instantiateLevels ks us canon))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_GROUP_CREST THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_fvarRange(source_instantiateLevels ks us cty)=0 /\
    source_bvarBound(source_instantiateLevels ks us cty)=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INSTANTIATE_CLOSED THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CANON_CREST_LEVELS THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC UC_SUBST_PARAMETER_VECTOR THEN ASM_REWRITE_TAC[]);;
let SOURCE_FRAME_CREST_READING = prove
 (`!names gnames ks us ds holes cty canon S cval env phi d target base.
   source_nameNodup ks /\ LENGTH us=LENGTH ks /\ source_closedWithParams ks cty /\
   (!c. MEM c gnames <=> MEM c names) /\ LENGTH gnames<=LENGTH holes /\
   source_nestCanonCrest names(MAP LParam ks)(LENGTH ds)cty=SOME canon /\
   ~source_nestOcc names 0 0 canon /\ ALL(\h. source_bvarBound h=0)(APPEND ds holes) ==>
   ?crest. source_nestCrest gnames us ds holes(source_instantiateLevels ks us cty)=SOME crest /\
    interp S cval env(source_readAt d crest)phi target=
    interp S cval env(source_readAt(LENGTH ds+LENGTH names)canon)(Level_substFn phi ks us)
     (source_keyImageFrame S cval env phi d target
       (APPEND ds(source_reorderedHoles names gnames holes))base)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(source_instantiateLevels ks us cty)=0 /\
    source_bvarBound(source_instantiateLevels ks us cty)=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INSTANTIATE_CLOSED THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestCanonCrest names us(LENGTH(ds:kexpr list))(source_instantiateLevels ks us cty)=
    SOME(source_instantiateLevels ks us canon)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CANON_CREST_LEVELS THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC UC_SUBST_PARAMETER_VECTOR THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_exprParams ks canon` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CANON_CREST_EXPR_PARAMS THEN
    MAP_EVERY EXISTS_TAC[`names:kname list`;`MAP LParam ks`;`LENGTH(ds:kexpr list)`;`cty:kexpr`] THEN
    ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  MP_TAC(SPECL[`names:kname list`;`gnames:kname list`;`ds:kexpr list`;`holes:kexpr list`;`us:klevel list`;
    `source_instantiateLevels ks us cty`;`source_instantiateLevels ks us canon`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`target:num->V`;`base:num->V`]
      SOURCE_GROUP_CREST_READING) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `crest:kexpr` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_READ_AT_LEVELS THEN ASM_REWRITE_TAC[]);;
let source_frame_crest_reading_theorems=[
 "SOURCE_FRAME_CREST_SYNTAX",SOURCE_FRAME_CREST_SYNTAX;
 "SOURCE_FRAME_CREST_READING",SOURCE_FRAME_CREST_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FRAME CREST READING VERIFIED] %s\n%!" name)source_frame_crest_reading_theorems;;
