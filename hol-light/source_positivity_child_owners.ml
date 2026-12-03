(* Computed parent positions, not equality of trees, determine whether
   a child's active hole is inherited or belongs to its calling group. *)
open Con_leche;;
open Source_positivity_admissible_values;;
open Source_positivity_hole_owner;;
let SOURCE_POS_CHILD_OWNER_ANCESTOR = prove
 (`!ctx rows b child i. b<child /\ source_posParent rows child=b ==>
   source_posOwnerAt ctx rows child(source_hiAt ctx 0+i)=
    if i<LENGTH(source_posAnc(source_posIndexedNode rows b))
    then source_posOwnerAt ctx rows b(source_hiAt ctx 0+i) else b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(child=0) /\ source_posOwnerParent rows child=b` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[LT];ASM_MESON_TAC[SOURCE_POS_OWNER_PARENT;LT]];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_POS_OWNER_AT;GSYM NOT_LE;LE_ADD;ADD_SUB2] THEN
  GEN_REWRITE_TAC LAND_CONV[SOURCE_POS_OWNER_STEP] THEN ASM_REWRITE_TAC[NOT_LE]);;
let SOURCE_POS_CHILD_INHERITED_OWNER = prove
 (`!ctx rows b child i. b<child /\ source_posParent rows child=b /\
   i<LENGTH(source_posAnc(source_posIndexedNode rows b)) ==>
   source_posOwnerAt ctx rows child(source_hiAt ctx 0+i)=source_posOwnerAt ctx rows b(source_hiAt ctx 0+i)`,
  SIMP_TAC[SOURCE_POS_CHILD_OWNER_ANCESTOR]);;
let SOURCE_POS_CHILD_CURRENT_OWNER = prove
 (`!ctx rows b child i. b<child /\ source_posParent rows child=b /\
   LENGTH(source_posAnc(source_posIndexedNode rows b))<=i ==>
   source_posOwnerAt ctx rows child(source_hiAt ctx 0+i)=b`,
  SIMP_TAC[SOURCE_POS_CHILD_OWNER_ANCESTOR;GSYM NOT_LT]);;
let SOURCE_POS_ROOT_CHILD_OWNER = prove
 (`!ctx rows child slot. 0<child /\ source_posParent rows child=0 ==>
   source_posOwnerAt ctx rows child slot=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_OWNER_AT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_posOwnerParent rows child=0` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_OWNER_PARENT;LT];ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV[SOURCE_POS_OWNER_STEP] THEN ASM_REWRITE_TAC[SOURCE_POS_OWNER_ZERO] THEN
  COND_CASES_TAC THEN REWRITE_TAC[SOURCE_POS_OWNER_ZERO]);;
let source_positivity_child_owners_theorems=[
 "SOURCE_POS_CHILD_OWNER_ANCESTOR",SOURCE_POS_CHILD_OWNER_ANCESTOR;
 "SOURCE_POS_CHILD_INHERITED_OWNER",SOURCE_POS_CHILD_INHERITED_OWNER;
 "SOURCE_POS_CHILD_CURRENT_OWNER",SOURCE_POS_CHILD_CURRENT_OWNER;
 "SOURCE_POS_ROOT_CHILD_OWNER",SOURCE_POS_ROOT_CHILD_OWNER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CHILD OWNERS VERIFIED] %s\n%!" name)source_positivity_child_owners_theorems;;
