(* The computed owner supplies the exact named interpretation of the
   selected ancestor hole, at the owner's inherited true valuation. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_occurrence_lookup;;
open Source_positivity_node_frames;;
open Source_positivity_indexed_parent_frame;;
open Source_positivity_owner_frame;;
open Source_positivity_owner_position;;
open Source_positivity_readback_context;;
open Source_extended_group_readback;;
let SOURCE_POS_OWNER_READING = prove
 (`!S cval env phi ctx ts rows b i owner h r dt target.
   source_posOwnerOrigin ts ctx rows b i owner /\
   source_nthOption(REVERSE(source_posAnc(source_posIndexedNode rows b)))i=SOME h /\
   source_posNodeFrame r env ctx(source_posIndexedNode rows owner) /\
   source_nestStackClosed(source_posAnc(source_posIndexedNode rows owner)) /\
   ALL(\a. source_bvarBound a=0)(source_ctxParams ctx) ==>
   source_posReadback S cval env phi ctx(source_posAnc(source_posIndexedNode rows b))dt target
    (source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows b)))-1-(source_hiAt ctx 0+i))=
   interp S cval env(source_readAt(source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows owner))))
    (mkAppN(EConst(source_keyName(source_holeKey h))(source_keyLevels(source_holeKey h)))
      (source_keyArgs(source_holeKey h))))phi
    (source_posReadback S cval env phi ctx(source_posAnc(source_posIndexedNode rows owner))dt target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ts:source_pos_tree list`;`ctx:source_nest_ctx`;`rows:(source_pos_tree#num#num)list`;
   `b:num`;`i:num`;`owner:num`;`h:source_nest_hole`]SOURCE_POS_OWNER_HOLE_POSITION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `p:kname#kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `LENGTH(source_posAnc(source_posIndexedNode rows owner))<=i /\
   ?prefix. source_posAnc(source_posIndexedNode rows b)=APPEND prefix(source_posExtendedStack ctx(source_posIndexedNode rows owner))`
   (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `prefix:source_nest_hole list` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_POS_OWNER_ORIGIN];ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx 0+i=source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows owner)))+
    (i-LENGTH(source_posAnc(source_posIndexedNode rows owner)))` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;GSYM ADD_ASSOC] THEN
    AP_TERM_TAC THEN ASM_MESON_TAC[SUB_ADD;ADD_SYM];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `ctx:source_nest_ctx`;`source_posAnc(source_posIndexedNode rows owner)`;`prefix:source_nest_hole list`;
   `dt:num`;`target:num->V`;`source_keyLevels(source_posKey(source_posIndexedNode rows owner))`;
   `source_keyArgs(source_posKey(source_posIndexedNode rows owner))`;`source_posGroup(source_posIndexedNode rows owner)`;
   `source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows owner)))`;
   `i-LENGTH(source_posAnc(source_posIndexedNode rows owner))`;`p:kname#kexpr`]SOURCE_EXTENDED_GROUP_READBACK_SLOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(ASSUME `source_posNodeFrame r env ctx(source_posIndexedNode rows owner)`) THEN
    REWRITE_TAC[SOURCE_POS_NODE_FRAME] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_POS_EXTENDED_STACK;SOURCE_HOLEKEY;SOURCE_KEYNAME;SOURCE_KEYLEVELS;SOURCE_KEYARGS]);;
let source_positivity_owner_reading_theorems=[
 "SOURCE_POS_OWNER_READING",SOURCE_POS_OWNER_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY OWNER READING VERIFIED] %s\n%!" name)source_positivity_owner_reading_theorems;;
