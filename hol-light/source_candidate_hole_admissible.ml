(* Candidate group holes satisfy the actual added-own admissibility
   predicate; rejected index spines agree with the true carrier hole. *)
open Con_leche;;
open Source_admissible_carrier_holes;;
open Source_stored_hole_support;;
open Source_container_index_agreement;;
open Source_stored_group_values;;
open Source_stored_lfp_data;;
open Source_hole_values;;
open Set_model_nested_kit;;
let SOURCE_LFP_CANDIDATE_HOLE_ADMISSIBLE = prove
 (`!S D phi rho target X b m G. SetTheory S /\ m<source_lfpWidth D /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi rho)X /\
   source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi rho target(source_lfpIndices D m) ==>
   source_lfpHoleAdmissible S D phi target b m
    (c_nestAddOwn(st_core S)G b(source_lfpWidth D)(source_lfpIndexSpace S D phi target)X)
    (source_lfpHole S D phi rho X m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!xs. source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi rho(source_lfpIndices D m)xs <=>
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi target(source_lfpIndices D m)xs` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_TELE_EQ_SPINE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_HOLE_ADMISSIBLE] THEN MAP_EVERY X_GEN_TAC[`xs:V list`;`y:V`] THEN STRIP_TAC THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[C_NEST_ADD_OWN] THEN DISJ2_TAC THEN ASM_REWRITE_TAC[GSYM st_mem;GSYM st_app] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_LFP_FITTED_INDEX_MEMBER THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `spine_apps S(source_lfpHole S D phi rho X m)xs=st_app S(X m)(source_tupW S(source_lfpIndexLevel D phi m)xs)` ASSUME_TAC THENL
       [REWRITE_TAC[SOURCE_LFP_HOLE] THEN MATCH_MP_TAC SOURCE_HOLE_FAMILY_APP THEN ASM_REWRITE_TAC[];
        ASM_MESON_TAC[]]];
    MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`phi:kname->num`;`rho:num->V`;`target:num->V`;`X:num->V`;
     `source_lfpCarrier S D phi target`;`m:num`;`xs:V list`]SOURCE_LFP_HOLE_INVALID) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_LFP_CARRIER_TYPED THEN ASM_REWRITE_TAC[];ASM_MESON_TAC[]]]);;
let source_candidate_hole_admissible_theorems=["SOURCE_LFP_CANDIDATE_HOLE_ADMISSIBLE",SOURCE_LFP_CANDIDATE_HOLE_ADMISSIBLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CANDIDATE HOLE ADMISSIBLE VERIFIED] %s\n%!" name)source_candidate_hole_admissible_theorems;;
