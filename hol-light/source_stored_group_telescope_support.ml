(* Telescope accessibility supplies actual occurrence supports inside the
   candidate-independent bound for the executed group assignments. *)
open Con_leche;;
open Source_stored_group_telescope_bound;;
open Source_stored_group_relation;;
open Source_stored_group_slots;;
open Source_recursive_telescope_access;;
let SOURCE_LFP_GROUP_TELESCOPE_SUPPORT = prove
 (`!S cval env phi D psi key grp ord af fs rho X k q rel xs.
   SetTheory S /\ LENGTH grp<=k /\
   (!n s s'. source_telescopeAgree k ord n s s' ==> af n s=af n s') /\
   source_ordinaryReadings S cval env phi k ord 0 fs /\
   source_teleAcc S cval env phi(source_lfpLevel D psi)af 0(source_lfpGroupOccurrence D grp q)
    (source_lfpGroupRel S D psi grp key rel)fs /\ rel rho rho /\
   c_inTupleSpace(st_core S)(source_lfpLevel D psi)(source_lfpWidth D)
    (source_lfpIndexSpace S D psi(key rho))X /\
   source_spineFit S cval env phi(source_lfpGroupFrame S D psi key grp rho X)fs xs ==>
   ?b g:V->num#V list#V.
    c_subset(st_core S)b(source_lfpGroupTelescopeBound S cval env phi D psi key grp ord af fs rho) /\
    (!z. st_mem S z b ==> source_occAdm(source_lfpGroupOccurrence D grp q)(g z) /\
     source_occHolds S(source_lfpGroupFrame S D psi key grp rho X)(g z)) /\
    (!rho' Y. rel rho rho' /\
     c_inTupleSpace(st_core S)(source_lfpLevel D psi)(source_lfpWidth D)
      (source_lfpIndexSpace S D psi(key rho'))Y /\
     (!z. st_mem S z b ==> source_occHolds S(source_lfpGroupFrame S D psi key grp rho' Y)(g z)) ==>
     source_spineFit S cval env phi(source_lfpGroupFrame S D psi key grp rho' Y)fs xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fs:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `source_lfpLevel D psi`;`k:num`;`ord:num->bool`;`af:num->(num->V)->V`;`0`;
   `source_lfpGroupOccurrence D grp q`;`source_lfpGroupRel S D psi grp key rel`;
   `source_lfpGroupFrame S D psi key grp rho X`;`xs:V list`]SOURCE_TELESCOPE_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[SOURCE_LFP_GROUP_REL;SOURCE_LFP_GROUP_FRAME] THEN
    MAP_EVERY EXISTS_TAC[`rho:num->V`;`rho:num->V`;`X:num->V`;`X:num->V`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:V`(X_CHOOSE_THEN `g:V->num#V list#V`
    (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "keep_fields"))))) THEN
  MAP_EVERY EXISTS_TAC[`b:V`;`g:V->num#V list#V`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
     `D:source_lfp_datum`;`psi:kname->num`;`key:(num->V)->num->V`;`grp:(kname#kexpr)list`;
     `ord:num->bool`;`af:num->(num->V)->V`;`fs:kexpr list`;`rho:num->V`;`X:num->V`;`k:num`]
      SOURCE_LFP_GROUP_TELESCOPE_BOUND_AT) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC[`rho':num->V`;`Y:num->V`] THEN STRIP_TAC THEN
    USE_THEN "keep_fields"(MATCH_MP_TAC o SPEC `source_lfpGroupFrame S D psi key grp rho' Y`) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SOURCE_LFP_GROUP_REL;SOURCE_LFP_GROUP_FRAME] THEN
    MAP_EVERY EXISTS_TAC[`rho:num->V`;`rho':num->V`;`X:num->V`;`Y:num->V`] THEN ASM_REWRITE_TAC[]]);;
let source_stored_group_telescope_support_theorems=[
 "SOURCE_LFP_GROUP_TELESCOPE_SUPPORT",SOURCE_LFP_GROUP_TELESCOPE_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP TELESCOPE SUPPORT VERIFIED] %s\n%!" name)source_stored_group_telescope_support_theorems;;
