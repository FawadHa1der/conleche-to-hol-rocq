(* Full-arity stored holes preserve inclusion across the actual equal
   index telescopes, including their off-domain empty/point behavior. *)
open Con_leche;;
open Set_theory_tuple;;
open Source_stored_group_values;;
open Source_recursive_holes;;
open Source_container_index_agreement;;
let SOURCE_LFP_INDEX_TELE_EQ_SPACE = prove
 (`!S D phi rho sigma.
   (!m. m<source_lfpWidth D ==> source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi rho sigma(source_lfpIndices D m)) ==>
   !m. m<source_lfpWidth D ==> source_lfpIndexSpace S D phi rho m=source_lfpIndexSpace S D phi sigma m`,
  REWRITE_TAC[SOURCE_LFP_INDEX_SPACE] THEN MESON_TAC[SOURCE_TELE_EQ_TOWER]);;
let SOURCE_LFP_FRAME_HOLE_MONO = prove
 (`!S D phi rho sigma X Y m vs.
   SetTheory S /\ m<source_lfpWidth D /\ LENGTH vs=LENGTH(source_lfpIndices D m) /\
   (!n. n<source_lfpWidth D ==> source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi rho sigma(source_lfpIndices D n)) /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi rho)X /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi sigma)Y /\
   c_tupleLe(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D phi rho)X Y ==>
   source_subsetV S(spine_apps S(source_lfpHole S D phi rho X m)vs)
    (spine_apps S(source_lfpHole S D phi sigma Y m)vs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. n<source_lfpWidth D ==> source_lfpIndexSpace S D phi rho n=source_lfpIndexSpace S D phi sigma n` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_INDEX_TELE_EQ_SPACE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi rho)Y` ASSUME_TAC THENL
   [UNDISCH_TAC `c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi sigma)Y` THEN
    REWRITE_TAC[c_inTupleSpace] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpHole S D phi sigma Y m=source_lfpHole S D phi rho Y m` SUBST1_TAC THENL
   [MP_TAC(SPECL[`source_lfpIndices D m`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
     `phi:kname->num`;`rho:num->V`;`sigma:num->V`]SOURCE_TELE_EQ_HOLE) THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `\vs:V list. st_app S(Y m)(source_tupW S(source_lfpIndexLevel D phi m)vs)`) THEN
    REWRITE_TAC[GSYM SOURCE_LFP_HOLE] THEN MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_HOLE] THEN MATCH_MP_TAC SOURCE_CANDIDATE_HOLE_MONOTONE THEN
  MAP_EVERY EXISTS_TAC[`source_lfpLevel D phi`;`source_lfpWidth D`;`source_lfpIndexSpace S D phi rho`] THEN
  ASM_REWRITE_TAC[SOURCE_LFP_INDEX_SPACE]);;
let source_stored_frame_hole_mono_theorems=[
 "SOURCE_LFP_INDEX_TELE_EQ_SPACE",SOURCE_LFP_INDEX_TELE_EQ_SPACE;
 "SOURCE_LFP_FRAME_HOLE_MONO",SOURCE_LFP_FRAME_HOLE_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED FRAME HOLE MONO VERIFIED] %s\n%!" name)source_stored_frame_hole_mono_theorems;;
