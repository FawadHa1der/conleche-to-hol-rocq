(* Uniform telescope occurrence support becomes support in the actual
   indexed tuple. The bound is fixed before choosing the candidate. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Set_theory_tuple;;
open Set_model_access;;
open Source_recursive_candidate_frames;;
open Source_recursive_coordinate_support;;
open Source_recursive_telescope_access;;
let SOURCE_CANDIDATE_BOUND = new_definition
 `source_candidateBound S cval env phi params w k ids iws indices fs ord af =
   source_telescopeBound S cval env phi w ord af fs 0
     (source_candidateFrame S cval env phi params k ids iws(c_emptyTup(st_core S)indices))`;;
let SOURCE_CANDIDATE_BOUND_SMALL = prove
 (`!S cval env phi params w k ids iws indices fs ord af. SetTheory S ==>
   source_smallAt S w(source_candidateBound S cval env phi params w k ids iws indices fs ord af)`,
  REWRITE_TAC[SOURCE_CANDIDATE_BOUND] THEN MESON_TAC[SOURCE_TELESCOPE_BOUND_SMALL]);;
let SOURCE_TELESCOPE_TUPLE_SUPPORT = prove
 (`!S cval env phi params w k ids iws indices fs ord af X xs. SetTheory S /\
   (!m. m<k ==> indices m=source_fieldTower S cval env phi params(iws m)(ids m)) /\
   (!n s s'. source_telescopeAgree k ord n s s' ==> af n s=af n s') /\
   source_ordinaryReadings S cval env phi k ord 0 fs /\
   source_teleAcc S cval env phi w af 0(source_memberOccurrence k ids)
     (source_candidateRel S cval env phi params w k ids iws indices)fs /\
   c_inTupleSpace(st_core S)w k indices X /\
   source_spineFit S cval env phi(source_candidateFrame S cval env phi params k ids iws X)fs xs ==>
   ?b g:V->num#V#V.
     c_subset(st_core S)b(source_candidateBound S cval env phi params w k ids iws indices fs ord af) /\
     (!j. st_mem S j b ==> c_inTup(st_core S)k indices X(g j)) /\
     !Y. c_inTupleSpace(st_core S)w k indices Y /\ (!j. st_mem S j b ==> c_inTup(st_core S)k indices Y(g j)) ==>
       source_spineFit S cval env phi(source_candidateFrame S cval env phi params k ids iws Y)fs xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fs:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `w:num`;`k:num`;`ord:num->bool`;`af:num->(num->V)->V`;`0`;`source_memberOccurrence k ids`;
    `source_candidateRel S cval env phi params w k ids iws indices`;
    `source_candidateFrame S cval env phi params k ids iws X`;`xs:V list`]SOURCE_TELESCOPE_SUPPORT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[SOURCE_CANDIDATE_REL_FRAMES] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:V`(X_CHOOSE_THEN `g:V->num#V list#V`
    (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "spine_support"))))) THEN
  SUBGOAL_THEN `source_telescopeBound S cval env phi w ord af fs 0
    (source_candidateFrame S cval env phi params k ids iws X)=
    source_candidateBound S cval env phi params w k ids iws indices fs ord af` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_CANDIDATE_BOUND] THEN MATCH_MP_TAC SOURCE_CANDIDATE_BOUND_FIXED THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`source_coordinateSupport S cval env phi params k ids b g`;
    `\j:V. source_tupleOccurrence S k iws((g:V->num#V list#V)j)`] THEN BETA_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC C_SUBSET_TRANS THEN EXISTS_TAC `b:V` THEN
    ASM_SIMP_TAC[SOURCE_COORDINATE_SUPPORT_SUBSET] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_COORDINATE_SUPPORT_HELD THEN ASM_REWRITE_TAC[GSYM SOURCE_CANDIDATE_FRAME];
    X_GEN_TAC `Y:num->V` THEN STRIP_TAC THEN
    USE_THEN "spine_support" (MATCH_MP_TAC o SPEC `source_candidateFrame S cval env phi params k ids iws Y`) THEN
    ASM_SIMP_TAC[SOURCE_CANDIDATE_REL_FRAMES] THEN
    REWRITE_TAC[SOURCE_CANDIDATE_FRAME] THEN MATCH_MP_TAC SOURCE_COORDINATE_SUPPORT_TRANSFER THEN
    MAP_EVERY EXISTS_TAC[`w:num`;`indices:num->V`;`X:num->V`] THEN ASM_REWRITE_TAC[GSYM SOURCE_CANDIDATE_FRAME]]);;
let source_recursive_tuple_support_theorems = [
 "SOURCE_CANDIDATE_BOUND_SMALL",SOURCE_CANDIDATE_BOUND_SMALL;
 "SOURCE_TELESCOPE_TUPLE_SUPPORT",SOURCE_TELESCOPE_TUPLE_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE TUPLE SUPPORT VERIFIED] %s\n%!" name)source_recursive_tuple_support_theorems;;
