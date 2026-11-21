(* The actual root and owner lookups select real members, so the finite
   recursion's width guards follow from source metadata. *)
open Con_leche;;
open Source_recursive_root_occurrences;;
open Source_positivity_owner_hole;;
open Source_stored_group_selection;;
open Source_stored_lfp_state;;
let SOURCE_NEST_ROOT_MEMBER = prove
 (`!ctx prog slot h. slot<source_hiAt ctx 0 /\ source_nestHoleAt ctx prog slot=SOME h ==>
   MEM(source_keyName(source_holeKey h))(source_ctxNames ctx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNumParams ctx<=slot /\ source_nestHoleAt ctx[]slot=SOME h` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_HOLE_RANGE;SOURCE_NEST_ROOT_LOOKUP];ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[SOURCE_NEST_HOLE_AT;REVERSE;APPEND_NIL;SOURCE_ROOT_HOLES;
    SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP_SOME;ASSUME `source_ctxNumParams ctx<=slot`]
   (ASSUME `source_nestHoleAt ctx[]slot=SOME h`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:kname` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_HOLEKEY;SOURCE_KEYNAME] THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL]);;
let SOURCE_POS_OWNER_MEMBER = prove
 (`!S D env cval roots ctx rows b i owner h.
   source_lfpFormerRecord S D env cval /\
   (!name. MEM name(MAP FST(source_posGroup(source_posIndexedNode rows owner))) <=> MEM name(source_lfpNames D)) /\
   source_posOwnerOrigin roots ctx rows b i owner /\
   source_nthOption(REVERSE(source_posAnc(source_posIndexedNode rows b)))i=SOME h ==>
   source_lfpMember D(source_keyName(source_holeKey h))<source_lfpWidth D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`roots:source_pos_tree list`;`ctx:source_nest_ctx`;`rows:(source_pos_tree#num#num)list`;
   `b:num`;`i:num`;`owner:num`;`h:source_nest_hole`]SOURCE_POS_OWNER_HOLE_DATA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `p:kname#kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `MEM(FST(p:kname#kexpr))(source_lfpNames D)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM_MAP];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_HOLEKEY;SOURCE_KEYNAME] THEN
  ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED;SOURCE_LFP_FORMER_RECORD]);;
let source_positivity_hole_members_theorems=[
 "SOURCE_NEST_ROOT_MEMBER",SOURCE_NEST_ROOT_MEMBER;
 "SOURCE_POS_OWNER_MEMBER",SOURCE_POS_OWNER_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY HOLE MEMBERS VERIFIED] %s\n%!" name)source_positivity_hole_members_theorems;;
