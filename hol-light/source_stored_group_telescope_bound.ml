(* The finite telescope bound uses a fixed empty tuple only after proving
   invariance under changes to the actual candidate group values. *)
open Con_leche;;
open Source_stored_group_slots;;
open Source_recursive_telescope_access;;
let SOURCE_LFP_GROUP_TELESCOPE_BOUND = new_definition
 `source_lfpGroupTelescopeBound S cval env phi D psi key grp ord af fs rho=
   source_telescopeBound S cval env phi(source_lfpLevel D psi)ord af fs 0
    (source_lfpGroupFrame S D psi key grp rho(\m. st_empty S))`;;
let SOURCE_LFP_GROUP_CANDIDATE_AGREE = prove
 (`!S D psi key grp rho X Y k ord. LENGTH grp<=k ==>
   source_telescopeAgree k ord 0(source_lfpGroupFrame S D psi key grp rho X)
    (source_lfpGroupFrame S D psi key grp rho Y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_TELESCOPE_AGREE;ADD_CLAUSES;LT] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(grp:(kname#kexpr)list)<=i` ASSUME_TAC THENL
   [ASM_MESON_TAC[LE_TRANS];ASM_SIMP_TAC[SOURCE_LFP_GROUP_FRAME_OUTER]]);;
let SOURCE_LFP_GROUP_TELESCOPE_BOUND_SMALL = prove
 (`!S cval env phi D psi key grp ord af fs rho. SetTheory S ==>
   source_smallAt S(source_lfpLevel D psi)
    (source_lfpGroupTelescopeBound S cval env phi D psi key grp ord af fs rho)`,
  REWRITE_TAC[SOURCE_LFP_GROUP_TELESCOPE_BOUND] THEN MESON_TAC[SOURCE_TELESCOPE_BOUND_SMALL]);;
let SOURCE_LFP_GROUP_TELESCOPE_BOUND_AT = prove
 (`!S cval env phi D psi key grp ord af fs rho X k.
   SetTheory S /\ LENGTH grp<=k /\
   (!n s s'. source_telescopeAgree k ord n s s' ==> af n s=af n s') /\
   source_ordinaryReadings S cval env phi k ord 0 fs ==>
   source_telescopeBound S cval env phi(source_lfpLevel D psi)ord af fs 0
    (source_lfpGroupFrame S D psi key grp rho X)=
   source_lfpGroupTelescopeBound S cval env phi D psi key grp ord af fs rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_GROUP_TELESCOPE_BOUND] THEN
  MATCH_MP_TAC SOURCE_TELESCOPE_BOUND_AGREE THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_LFP_GROUP_CANDIDATE_AGREE THEN ASM_REWRITE_TAC[]);;
let source_stored_group_telescope_bound_theorems=[
 "SOURCE_LFP_GROUP_CANDIDATE_AGREE",SOURCE_LFP_GROUP_CANDIDATE_AGREE;
 "SOURCE_LFP_GROUP_TELESCOPE_BOUND_SMALL",SOURCE_LFP_GROUP_TELESCOPE_BOUND_SMALL;
 "SOURCE_LFP_GROUP_TELESCOPE_BOUND_AT",SOURCE_LFP_GROUP_TELESCOPE_BOUND_AT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP TELESCOPE BOUND VERIFIED] %s\n%!" name)source_stored_group_telescope_bound_theorems;;
