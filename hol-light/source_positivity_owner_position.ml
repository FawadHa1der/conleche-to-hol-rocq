(* The owner retains the precise member position, including repeated
   occurrences of the same constructor tree in the finite forest. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_occurrence_lookup;;
open Source_positivity_indexed_parent_frame;;
open Source_positivity_owner_frame;;
open Source_positivity_owner_hole;;
open Source_recursive_group_occurrences;;
open Source_canonical_context;;
let SOURCE_POS_OWNER_HOLE_POSITION = prove
 (`!ts ctx rows b i owner h.
   source_posOwnerOrigin ts ctx rows b i owner /\
   source_nthOption(REVERSE(source_posAnc(source_posIndexedNode rows b)))i=SOME h ==>
   ?p. source_nthOption(source_posGroup(source_posIndexedNode rows owner))
      (i-LENGTH(source_posAnc(source_posIndexedNode rows owner)))=SOME p /\
    h=SourceNestHole(SourceNestKey(FST p)(source_keyLevels(source_posKey(source_posIndexedNode rows owner)))
     (source_keyArgs(source_posKey(source_posIndexedNode rows owner))))
     (source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows owner))))`,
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
  ASM_REWRITE_TAC[SOURCE_POS_EXTENDED_STACK_NEWS;REVERSE_APPEND;REVERSE_REVERSE;SOURCE_NTH_APPEND_SPLIT;LENGTH_REVERSE;
    SOURCE_POS_NEW_HOLES;SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP_SOME] THEN MESON_TAC[]);;
let source_positivity_owner_position_theorems=[
 "SOURCE_POS_OWNER_HOLE_POSITION",SOURCE_POS_OWNER_HOLE_POSITION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY OWNER POSITION VERIFIED] %s\n%!" name)source_positivity_owner_position_theorems;;
