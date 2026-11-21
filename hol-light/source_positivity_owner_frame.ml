(* Fuelled hole-owner lookup identifies an actual earlier frame. The
   owner group contains the hole coordinate and its complete stack is a
   suffix of the current ancestor stack. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_annotation;;
open Source_positivity_occurrence_lookup;;
open Source_positivity_hole_owner;;
open Source_positivity_forest_depth;;
open Source_positivity_indexed_parent_frame;;
let SOURCE_POS_OWNER_ORIGIN = new_definition
 `source_posOwnerOrigin ts ctx rows b i owner <=>
   1<=owner /\ owner<b /\ owner<1+LENGTH(source_posForest ts) /\
   source_posNodeDepth ts(source_posIndexedNode rows owner)<source_posNodeDepth ts(source_posIndexedNode rows b) /\
   LENGTH(source_posAnc(source_posIndexedNode rows owner))<=i /\
   i<LENGTH(source_posExtendedStack ctx(source_posIndexedNode rows owner)) /\
   ?prefix. source_posAnc(source_posIndexedNode rows b)=APPEND prefix(source_posExtendedStack ctx(source_posIndexedNode rows owner))`;;
let SOURCE_POS_OWNER_ORIGIN_LIFT = prove
 (`!ts ctx rows b p i owner.
   p<b /\ source_posNodeDepth ts(source_posIndexedNode rows p)<source_posNodeDepth ts(source_posIndexedNode rows b) /\
   source_posAnc(source_posIndexedNode rows b)=source_posExtendedStack ctx(source_posIndexedNode rows p) /\
   source_posOwnerOrigin ts ctx rows p i owner ==> source_posOwnerOrigin ts ctx rows b i owner`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_posOwnerOrigin ts ctx rows p i owner` THEN REWRITE_TAC[SOURCE_POS_OWNER_ORIGIN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `prefix:source_nest_hole list` ASSUME_TAC))))))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LT_TRANS];ASM_MESON_TAC[LT_TRANS];
    EXISTS_TAC `APPEND(REVERSE(MAP(\q:kname#kexpr.
      SourceNestHole(SourceNestKey(FST q)(source_keyLevels(source_posKey(source_posIndexedNode rows p)))
       (source_keyArgs(source_posKey(source_posIndexedNode rows p))))
       (source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows p)))))
       (source_posGroup(source_posIndexedNode rows p))))prefix` THEN
    ASM_REWRITE_TAC[SOURCE_POS_EXTENDED_STACK;SOURCE_POS_GROUP_STACK;APPEND_ASSOC]]);;
let SOURCE_POS_OWNER_FRAME = prove
 (`!b ts r env ctx rows i.
   rows=source_posAnnotateForest ts 1 0 /\
   ALL(\t. source_posOcc t=[])ts /\ ALL(source_posNodeFrame r env ctx)(source_posForest ts) /\
   1<=b /\ b<1+LENGTH(source_posForest ts) /\ i<LENGTH(source_posAnc(source_posIndexedNode rows b)) ==>
   source_posOwnerOrigin ts ctx rows b i(source_posOwner rows b i)`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `b:num` THEN DISCH_THEN(LABEL_TAC "owner_induction") THEN
  MAP_EVERY X_GEN_TAC[`ts:source_pos_tree list`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
    `rows:(source_pos_tree#num#num)list`;`i:num`] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ts:source_pos_tree list`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
    `rows:(source_pos_tree#num#num)list`;`b:num`;`i:num`]SOURCE_POS_INDEXED_PARENT_FRAME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[SOURCE_POS_OWNER_STEP] THEN
  ASM_CASES_TAC `i<LENGTH(source_posAnc(source_posIndexedNode(source_posAnnotateForest ts 1 0)
    (source_posOwnerParent(source_posAnnotateForest ts 1 0)b)))` THEN
  ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC SOURCE_POS_OWNER_ORIGIN_LIFT THEN EXISTS_TAC `source_posOwnerParent rows b` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "owner_induction"(MP_TAC o SPEC `source_posOwnerParent rows b`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL[`ts:source_pos_tree list`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
       `rows:(source_pos_tree#num#num)list`;`i:num`]) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_POS_OWNER_ORIGIN] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(EXISTS_TAC `[]:source_nest_hole list` THEN ASM_REWRITE_TAC[APPEND]) THEN ASM_MESON_TAC[NOT_LT]]);;
let source_positivity_owner_frame_theorems=[
 "SOURCE_POS_OWNER_ORIGIN_LIFT",SOURCE_POS_OWNER_ORIGIN_LIFT;
 "SOURCE_POS_OWNER_FRAME",SOURCE_POS_OWNER_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY OWNER FRAME VERIFIED] %s\n%!" name)source_positivity_owner_frame_theorems;;
