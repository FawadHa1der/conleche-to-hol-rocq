(* Actual enumerated group images remain free-variable heads after the
   stored-name permutation; parameter images are unrestricted expressions. *)
open Con_leche;;
open Source_group_image_frame;;
open Source_group_replacement;;
open Source_universe_telescope;;
let SOURCE_REORDERED_GROUP_HEAD_IMAGE = prove
 (`!names ds grp hi m.
   (!c. MEM c(MAP FST grp) <=> MEM c names) /\ m<LENGTH names ==>
   ?i ty. source_nestKeyMap ds(source_reorderedHoles names(MAP FST grp)
    (source_mapIdx(\j p:kname#kexpr. EFVar(hi+j)(SND p))grp))(LENGTH ds+m)=SOME(EFVar i ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\h. ?i ty. h=EFVar i ty)
    (source_reorderedHoles names(MAP FST grp)(source_mapIdx(\j p:kname#kexpr. EFVar(hi+j)(SND p))grp))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_REORDERED_HOLES_ALL THEN
    ASM_REWRITE_TAC[LENGTH_MAP;SOURCE_ENUMERATED_GROUP_HOLES_SHAPE;LE_REFL] THEN
    REWRITE_TAC[SOURCE_MAP_IDX;ALL_MAP;o_DEF;GSYM ALL_MEM;MEM_MAP] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `m<LENGTH(source_reorderedHoles names(MAP FST grp)
    (source_mapIdx(\j p:kname#kexpr. EFVar(hi+j)(SND p))grp))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_REORDERED_HOLES;LENGTH_MAP];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_KEY_MAP_HOLE;SOURCE_NTH_OPTION;injectivity "option"] THEN
  UNDISCH_TAC `ALL(\h. ?i ty. h=EFVar i ty)
    (source_reorderedHoles names(MAP FST grp)(source_mapIdx(\j p:kname#kexpr. EFVar(hi+j)(SND p))grp))` THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `EL m(source_reorderedHoles names(MAP FST grp)
    (source_mapIdx(\j p:kname#kexpr. EFVar(hi+j)(SND p))grp))`) THEN
  ANTS_TAC THENL [MATCH_MP_TAC MEM_EL THEN ASM_REWRITE_TAC[];MESON_TAC[]]);;
let SOURCE_GROUP_RETURN_HEAD_NO_ARGS = prove
 (`!names ds grp hi m body ty ks us.
   (!c. MEM c(MAP FST grp) <=> MEM c names) /\ m<LENGTH names /\
   getAppFn body=EFVar(LENGTH ds+m)ty ==>
   getAppArgs(source_replaceFVars(source_nestKeyMap ds(source_reorderedHoles names(MAP FST grp)
    (source_mapIdx(\j p:kname#kexpr. EFVar(hi+j)(SND p))grp)))
      (getAppFn(source_instantiateLevels ks us body)))=[]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`names:kname list`;`ds:kexpr list`;`grp:(kname#kexpr)list`;`hi:num`;`m:num`]
    SOURCE_REORDERED_GROUP_HEAD_IMAGE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num`(X_CHOOSE_THEN `a:kexpr` ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_LEVELS_APP_PARTS;SOURCE_INSTANTIATELEVELS;SOURCE_REPLACE_FVARS;getAppArgs]);;
let source_group_return_head_theorems=[
 "SOURCE_REORDERED_GROUP_HEAD_IMAGE",SOURCE_REORDERED_GROUP_HEAD_IMAGE;
 "SOURCE_GROUP_RETURN_HEAD_NO_ARGS",SOURCE_GROUP_RETURN_HEAD_NO_ARGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GROUP RETURN HEAD VERIFIED] %s\n%!" name)source_group_return_head_theorems;;
