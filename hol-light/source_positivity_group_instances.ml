(* Fresh and reset walks retain every actual nestInstType output. These
   checks determine the source annotation for each enclosing frame hole. *)
open Con_leche;;
open Source_positivity_instantiated_derivation;;
open Source_container_group_indices;;
open Source_container_depth_lower;;
let SOURCE_POS_GROUP_INSTANCES_GROW = prove
 (`!ctx prog us ds n ni ty names grp.
   source_nestInstType ctx(source_hiAt ctx(LENGTH prog))(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx(source_hiAt ctx(LENGTH prog))us ds names[(n,ty)]=INR grp ==>
   source_posGroupInstances ctx prog us ds grp`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_GROUP_INSTANCES] THEN
  MATCH_MP_TAC SOURCE_NEST_GROW_GROUP_INSTANCES THEN
  MAP_EVERY EXISTS_TAC[`names:kname list`;`[(n:kname,ty:kexpr)]`] THEN
  ASM_REWRITE_TAC[MEM] THEN X_GEN_TAC `p:kname#kexpr` THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `ni:num` THEN ASM_REWRITE_TAC[FST;SND]);;
let SOURCE_POS_WALK_INSTANCE = prove
 (`!ctx prog us ds n ni ty.
   source_nestInstType ctx(source_hiAt ctx(LENGTH prog))(SourceNestKey n us ds)=INR(ni,ty) ==>
   source_nestInstType ctx(source_hiAt ctx(LENGTH(source_nestWalkStack ctx prog ds)))
    (SourceNestKey n us ds)=INR(ni,ty)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_NEST_WALK_STACK] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_NEST_INST_TYPE_LOWER THEN
  EXISTS_TAC `source_hiAt ctx(LENGTH(prog:source_nest_hole list))` THEN
  ASM_REWRITE_TAC[SOURCE_HI_AT;LENGTH;ADD_CLAUSES] THEN MESON_TAC[LE_ADD;ADD_ASSOC]);;
let SOURCE_POS_HOLE_TYPE = new_definition
 `source_posHoleType ctx h = match source_nestInstType ctx 0(source_holeKey h) with
   INR q -> SND q | INL err -> ESort LZero`;;
let SOURCE_POS_HOLE_TYPE_CHECKED = prove
 (`!ctx hi key ni ty base.
   source_nestInstType ctx hi key=INR(ni,ty) ==>
   source_posHoleType ctx(SourceNestHole key base)=ty`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_nestInstType ctx 0 key=INR(ni,ty)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_INST_TYPE_LOWER THEN EXISTS_TAC `hi:num` THEN ASM_REWRITE_TAC[LE_0];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_POS_HOLE_TYPE;SOURCE_HOLEKEY;SND]);;
let SOURCE_POS_GROUP_CHECKED_HOLE_TYPE = prove
 (`!ctx prog us ds grp p base.
   source_posGroupInstances ctx prog us ds grp /\ MEM p grp ==>
   source_posHoleType ctx(SourceNestHole(SourceNestKey(FST(p:kname#kexpr))us ds)base)=SND p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_GROUP_INSTANCES] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_POS_HOLE_TYPE_CHECKED THEN
  EXISTS_TAC `source_hiAt ctx(LENGTH(prog:source_nest_hole list))` THEN ASM_MESON_TAC[]);;
let source_positivity_group_instances_theorems=[
 "SOURCE_POS_GROUP_INSTANCES_GROW",SOURCE_POS_GROUP_INSTANCES_GROW;
 "SOURCE_POS_WALK_INSTANCE",SOURCE_POS_WALK_INSTANCE;
 "SOURCE_POS_HOLE_TYPE_CHECKED",SOURCE_POS_HOLE_TYPE_CHECKED;
 "SOURCE_POS_GROUP_CHECKED_HOLE_TYPE",SOURCE_POS_GROUP_CHECKED_HOLE_TYPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY GROUP INSTANCES VERIFIED] %s\n%!" name)source_positivity_group_instances_theorems;;
