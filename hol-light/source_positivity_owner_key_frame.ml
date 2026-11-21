(* The concrete hole-owner witness identifies its true parameter frame;
   later holes cannot change the earlier key's restored interpretation. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_annotation;;
open Source_positivity_occurrence_lookup;;
open Source_positivity_node_frames;;
open Source_positivity_owner_domain;;
open Source_positivity_owner_frame;;
open Source_positivity_indexed_parent_frame;;
open Source_positivity_owner_hole;;
open Source_positivity_readback_context;;
open Source_readback_suffix;;
open Source_stored_group_relation;;
let SOURCE_POS_OWNER_ANCESTOR_SUFFIX = prove
 (`!ts ctx rows b i owner. source_posOwnerOrigin ts ctx rows b i owner ==>
   ?prefix. source_posAnc(source_posIndexedNode rows b)=APPEND prefix(source_posAnc(source_posIndexedNode rows owner))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_OWNER_ORIGIN] THEN STRIP_TAC THEN
  EXISTS_TAC `APPEND(prefix:source_nest_hole list)(REVERSE(source_posNewHoles ctx(source_posIndexedNode rows owner)))` THEN
  ASM_REWRITE_TAC[SOURCE_POS_EXTENDED_STACK_NEWS;APPEND_ASSOC]);;
let SOURCE_POS_OWNER_KEY_FRAME = prove
 (`!S cval env phi ctx ts r rows b i owner h dt target.
   rows=source_posAnnotateForest ts 1 0 /\ 1<=b /\ b<1+LENGTH(source_posForest ts) /\
   ALL(source_posNodeFrame r env ctx)(source_posForest ts) /\
   ALL(\t. source_nestStackClosed(source_posAnc t))(source_posForest ts) /\
   ALL(\a. source_bvarBound a=0)(source_ctxParams ctx) /\
   source_posOwnerOrigin ts ctx rows b i owner /\
   source_nthOption(REVERSE(source_posAnc(source_posIndexedNode rows b)))i=SOME h ==>
   source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows b))))
    (source_keyArgs(source_holeKey h))
    (source_posReadback S cval env phi ctx(source_posAnc(source_posIndexedNode rows b))dt target)=
   source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows owner))))
    (source_keyArgs(source_posKey(source_posIndexedNode rows owner)))
    (source_posReadback S cval env phi ctx(source_posAnc(source_posIndexedNode rows owner))dt target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM(source_posIndexedNode rows b)(source_posForest ts) /\
    MEM(source_posIndexedNode rows owner)(source_posForest ts)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_POS_INDEXED_NODE_MEMBER THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_POS_OWNER_ORIGIN];ALL_TAC] THEN
  SUBGOAL_THEN `source_keyArgs(source_holeKey h)=source_keyArgs(source_posKey(source_posIndexedNode rows owner))` SUBST1_TAC THENL
   [MP_TAC(SPECL[`ts:source_pos_tree list`;`ctx:source_nest_ctx`;`rows:(source_pos_tree#num#num)list`;
      `b:num`;`i:num`;`owner:num`;`h:source_nest_hole`]SOURCE_POS_OWNER_HOLE_DATA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `p:kname#kexpr` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[SOURCE_HOLEKEY;SOURCE_KEYARGS];ALL_TAC] THEN
  SUBGOAL_THEN `?prefix. source_posAnc(source_posIndexedNode rows b)=APPEND prefix(source_posAnc(source_posIndexedNode rows owner))`
   (X_CHOOSE_THEN `prefix:source_nest_hole list` ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_POS_OWNER_ANCESTOR_SUFFIX];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestStackClosed(source_posAnc(source_posIndexedNode rows owner)) /\
    source_nestStackClosed(APPEND prefix(source_posAnc(source_posIndexedNode rows owner))) /\
    ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows owner))))
     (source_keyArgs(source_posKey(source_posIndexedNode rows owner)))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM;SOURCE_POS_NODE_FRAME];ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)[SOURCE_POS_READBACK] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)[SOURCE_POS_READBACK] THEN
  ONCE_REWRITE_TAC[ASSUME `source_posAnc(source_posIndexedNode rows b)=APPEND prefix(source_posAnc(source_posIndexedNode rows owner))`] THEN
  MATCH_MP_TAC SOURCE_NEST_READBACK_SUFFIX_KEY_FRAME THEN ASM_REWRITE_TAC[]);;
let source_positivity_owner_key_frame_theorems=[
 "SOURCE_POS_OWNER_ANCESTOR_SUFFIX",SOURCE_POS_OWNER_ANCESTOR_SUFFIX;
 "SOURCE_POS_OWNER_KEY_FRAME",SOURCE_POS_OWNER_KEY_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY OWNER KEY FRAME VERIFIED] %s\n%!" name)source_positivity_owner_key_frame_theorems;;
