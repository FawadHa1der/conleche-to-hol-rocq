(* The actual curried stored hole decodes fitting arguments to its indexed
   tuple coordinate. N2 makes rejected full-arity arguments independent of
   the candidate tuple and parameter frame, including empty/point cases. *)
open Con_leche;;
open Set_model_access;;
open Source_stored_group_values;;
open Source_container_index_agreement;;
let SOURCE_LFP_HOLE_FITTING = prove
 (`!S D phi params X m xs y. SetTheory S /\ m<source_lfpWidth D /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi params(source_lfpIndices D m)xs ==>
   (st_mem S y(spine_apps S(source_lfpHole S D phi params X m)xs) <=>
    c_inTup(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)X
      (m,source_tupW S(source_lfpIndexLevel D phi m)xs,y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S(source_tupW S(source_lfpIndexLevel D phi m)xs)(source_lfpIndexSpace S D phi params m)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_LFP_INDEX_SPACE] THEN ASM_SIMP_TAC[SOURCE_FIELD_TOWER_MEMBERS] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_LFP_HOLE;SOURCE_HOLE_FAMILY_APP;c_inTup;FST;SND;GSYM st_mem;GSYM st_app]);;
let SOURCE_LFP_HOLE_INVALID = prove
 (`!S D phi params params' X Y m xs. SetTheory S /\ m<source_lfpWidth D /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)X /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi params')Y /\
   source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi params params'(source_lfpIndices D m) /\
   LENGTH xs=LENGTH(source_lfpIndices D m) /\
   ~source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi params(source_lfpIndices D m)xs ==>
   spine_apps S(source_lfpHole S D phi params X m)xs=
   spine_apps S(source_lfpHole S D phi params' Y m)xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpHole S D phi params' Y m=source_lfpHole S D phi params Y m` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_LFP_HOLE] THEN ASM_MESON_TAC[SOURCE_TELE_EQ_HOLE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_HOLE] THEN MATCH_MP_TAC SOURCE_HOLE_NOFIT THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN X_GEN_TAC `ys:V list` THEN DISCH_TAC THENL
   [MATCH_MP_TAC SOURCE_FAMILY_NONPOINT THEN
    MAP_EVERY EXISTS_TAC[`source_lfpLevel D phi`;`source_lfpWidth D`;`source_lfpIndexSpace S D phi params`] THEN
    ASM_REWRITE_TAC[SOURCE_LFP_INDEX_SPACE] THEN ASM_SIMP_TAC[SOURCE_FIELD_TOWER_MEMBERS] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_FAMILY_NONPOINT THEN
    MAP_EVERY EXISTS_TAC[`source_lfpLevel D phi`;`source_lfpWidth D`;`source_lfpIndexSpace S D phi params'`] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SOURCE_LFP_INDEX_SPACE] THEN
    ASM_SIMP_TAC[SOURCE_FIELD_TOWER_MEMBERS] THEN
    ASM_MESON_TAC[SOURCE_TELE_EQ_SPINE]]);;
let source_stored_hole_support_theorems=[
 "SOURCE_LFP_HOLE_FITTING",SOURCE_LFP_HOLE_FITTING;
 "SOURCE_LFP_HOLE_INVALID",SOURCE_LFP_HOLE_INVALID];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED HOLE SUPPORT VERIFIED] %s\n%!" name)source_stored_hole_support_theorems;;
