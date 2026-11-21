(* Each indexed stack hole comes from the actual group of its computed
   owner occurrence, with that owner's exact levels, key and depth. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_occurrence_lookup;;
open Source_positivity_indexed_parent_frame;;
open Source_positivity_owner_frame;;
open Source_recursive_group_occurrences;;
let SOURCE_POS_NEW_HOLES = new_definition
 `source_posNewHoles ctx t=MAP(\p:kname#kexpr.
   SourceNestHole(SourceNestKey(FST p)(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t)))
    (source_hiAt ctx(LENGTH(source_posAnc t))))(source_posGroup t)`;;
let SOURCE_POS_EXTENDED_STACK_NEWS = prove
 (`!ctx t. source_posExtendedStack ctx t=APPEND(REVERSE(source_posNewHoles ctx t))(source_posAnc t)`,
  REWRITE_TAC[SOURCE_POS_EXTENDED_STACK;SOURCE_POS_GROUP_STACK;SOURCE_POS_NEW_HOLES]);;
let SOURCE_POS_OWNER_HOLE_MEMBER = prove
 (`!ts ctx rows b i owner h.
   source_posOwnerOrigin ts ctx rows b i owner /\
   source_nthOption(REVERSE(source_posAnc(source_posIndexedNode rows b)))i=SOME h ==>
   MEM h(source_posNewHoles ctx(source_posIndexedNode rows owner))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(i<LENGTH(source_posAnc(source_posIndexedNode rows owner))) /\
    i<LENGTH(source_posExtendedStack ctx(source_posIndexedNode rows owner))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_OWNER_ORIGIN;NOT_LT];ALL_TAC] THEN
  SUBGOAL_THEN `?prefix. source_posAnc(source_posIndexedNode rows b)=
    APPEND prefix(source_posExtendedStack ctx(source_posIndexedNode rows owner))`
   (X_CHOOSE_THEN `prefix:source_nest_hole list` ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_POS_OWNER_ORIGIN];ALL_TAC] THEN
  UNDISCH_TAC `source_nthOption(REVERSE(source_posAnc(source_posIndexedNode rows b)))i=SOME h` THEN
  ASM_SIMP_TAC[REVERSE_APPEND;SOURCE_NTH_APPEND_SPLIT;LENGTH_REVERSE] THEN
  ASM_REWRITE_TAC[SOURCE_POS_EXTENDED_STACK_NEWS;REVERSE_APPEND;REVERSE_REVERSE;SOURCE_NTH_APPEND_SPLIT;LENGTH_REVERSE] THEN
  MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL]);;
let SOURCE_POS_OWNER_HOLE_DATA = prove
 (`!ts ctx rows b i owner h.
   source_posOwnerOrigin ts ctx rows b i owner /\
   source_nthOption(REVERSE(source_posAnc(source_posIndexedNode rows b)))i=SOME h ==>
   ?p. MEM p(source_posGroup(source_posIndexedNode rows owner)) /\
    h=SourceNestHole(SourceNestKey(FST p)(source_keyLevels(source_posKey(source_posIndexedNode rows owner)))
     (source_keyArgs(source_posKey(source_posIndexedNode rows owner))))
     (source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows owner))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`ts:source_pos_tree list`;`ctx:source_nest_ctx`;`rows:(source_pos_tree#num#num)list`;
    `b:num`;`i:num`;`owner:num`;`h:source_nest_hole`]SOURCE_POS_OWNER_HOLE_MEMBER) THEN
  ASM_REWRITE_TAC[SOURCE_POS_NEW_HOLES;MEM_MAP] THEN MESON_TAC[]);;
let source_positivity_owner_hole_theorems=[
 "SOURCE_POS_EXTENDED_STACK_NEWS",SOURCE_POS_EXTENDED_STACK_NEWS;
 "SOURCE_POS_OWNER_HOLE_MEMBER",SOURCE_POS_OWNER_HOLE_MEMBER;
 "SOURCE_POS_OWNER_HOLE_DATA",SOURCE_POS_OWNER_HOLE_DATA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY OWNER HOLE VERIFIED] %s\n%!" name)source_positivity_owner_hole_theorems;;
