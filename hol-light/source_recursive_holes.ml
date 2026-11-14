(* Actual curried candidate holes are monotone even on ill-fitting
   full-length argument lists.  The latter case uses the shared empty/point
   behavior of the very same telescope, rather than assuming every hole
   occurrence has a fitting index spine. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_universe;;
open Set_theory_types;;
open Set_theory_family;;
open Set_theory_tuple;;
open Source_hole_frames;;
open Source_hole_spines;;
open Source_hole_values;;
open Source_hole_application;;
open Source_member_holes;;
open Source_field_towers;;
let SOURCE_HOLE_FAMILY_MONOTONE = prove
 (`!S cval env phi rho fs g g' xs. SetTheory S /\ LENGTH xs=LENGTH fs /\
   (!ys. source_spineFit S cval env phi rho fs ys ==> ~(g ys=st_pt S) /\ ~(g' ys=st_pt S) /\
     source_subsetV S(g ys)(g' ys)) ==>
   source_subsetV S(spine_apps S(source_holeFamily S cval env phi rho fs g)xs)
     (spine_apps S(source_holeFamily S cval env phi rho fs g')xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `source_spineFit S cval env phi rho fs xs` THENL
   [ASM_SIMP_TAC[SOURCE_HOLE_FAMILY_APP];
    SUBGOAL_THEN `spine_apps S(source_holeFamily S cval env phi rho fs g)xs=
      spine_apps S(source_holeFamily S cval env phi rho fs g')xs` SUBST1_TAC THENL
     [MATCH_MP_TAC SOURCE_HOLE_NOFIT THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      REWRITE_TAC[SOURCE_SUBSET_V]]]);;
let SOURCE_FAMILY_NONPOINT = prove
 (`!S w k indices X m idx. SetTheory S /\ c_inTupleSpace(st_core S)w k indices X /\
   m<k /\ st_mem S idx(indices m) ==> ~(st_app S(X m)idx=st_pt S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `c_mem(st_core S)(st_app S(X(m:num))idx)(c_strictU(st_core S)w)` ASSUME_TAC THENL
   [ASM_MESON_TAC[c_inTupleSpace;C_FAMSPACE_APP;SET_THEORY;st_mem;st_app];ALL_TAC] THEN
  ASM_CASES_TAC `w=0` THENL
   [ASM_MESON_TAC[c_strictU;c_tg;C_PT_NOT_MEM_PROP;SET_THEORY;st_pt];
    ASM_MESON_TAC[C_MEM_STRICTU_POS;C_STRICT;SET_THEORY;st_pt]]);;
let SOURCE_CANDIDATE_HOLE_MONOTONE = prove
 (`!S cval env phi params w k ids iws indices X Y m xs. SetTheory S /\ m<k /\
   c_inTupleSpace(st_core S)w k indices X /\ c_inTupleSpace(st_core S)w k indices Y /\
   c_tupleLe(st_core S)k indices X Y /\
   indices m=source_fieldTower S cval env phi params(iws m)(ids m) /\ LENGTH xs=LENGTH(ids m) ==>
   source_subsetV S
    (spine_apps S(source_holeFamily S cval env phi params(ids m)(\ys. st_app S(X m)(source_tupW S(iws m)ys)))xs)
    (spine_apps S(source_holeFamily S cval env phi params(ids m)(\ys. st_app S(Y m)(source_tupW S(iws m)ys)))xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_HOLE_FAMILY_MONOTONE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `ys:V list` THEN DISCH_TAC THEN
  SUBGOAL_THEN `st_mem S(source_tupW S(iws(m:num))ys)(indices m)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SOURCE_FIELD_TOWER_MEMBERS] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FAMILY_NONPOINT THEN MAP_EVERY EXISTS_TAC[`w:num`;`k:num`;`indices:num->V`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_FAMILY_NONPOINT THEN MAP_EVERY EXISTS_TAC[`w:num`;`k:num`;`indices:num->V`] THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `c_tupleLe(st_core S)k indices X Y` THEN REWRITE_TAC[c_tupleLe] THEN
    DISCH_THEN(fun th->MP_TAC(MATCH_MP(SPEC `m:num` th)(ASSUME `m:num<k`))) THEN
    REWRITE_TAC[c_famLe] THEN DISCH_THEN(MP_TAC o SPEC `source_tupW S(iws(m:num))ys`) THEN
    REWRITE_TAC[GSYM st_mem] THEN DISCH_THEN(fun th->MP_TAC(MATCH_MP th
      (ASSUME `st_mem S(source_tupW S(iws(m:num))ys)(indices m)`))) THEN
    REWRITE_TAC[c_subset;SOURCE_SUBSET_V;GSYM st_mem;GSYM st_app]]);;
let SOURCE_MEMBER_HOLE_MONOTONE = prove
 (`!S cval env phi params w k ids iws indices X Y m xs. SetTheory S /\ m<k /\
   c_inTupleSpace(st_core S)w k indices X /\ c_inTupleSpace(st_core S)w k indices Y /\
   c_tupleLe(st_core S)k indices X Y /\
   indices m=source_fieldTower S cval env phi params(iws m)(ids m) /\ LENGTH xs=LENGTH(ids m) ==>
   source_subsetV S
    (spine_apps S(source_consValues(source_memberHoles S cval env phi params k ids iws X)params(k-1-m))xs)
    (spine_apps S(source_consValues(source_memberHoles S cval env phi params k ids iws Y)params(k-1-m))xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_MEMBER_HOLES;SOURCE_CONS_VALUES_SEQ] THEN
  MATCH_MP_TAC SOURCE_CANDIDATE_HOLE_MONOTONE THEN MAP_EVERY EXISTS_TAC[`w:num`;`k:num`;`indices:num->V`] THEN
  ASM_REWRITE_TAC[]);;
let source_recursive_holes_theorems = [
 "SOURCE_HOLE_FAMILY_MONOTONE",SOURCE_HOLE_FAMILY_MONOTONE;
 "SOURCE_FAMILY_NONPOINT",SOURCE_FAMILY_NONPOINT;
 "SOURCE_CANDIDATE_HOLE_MONOTONE",SOURCE_CANDIDATE_HOLE_MONOTONE;
 "SOURCE_MEMBER_HOLE_MONOTONE",SOURCE_MEMBER_HOLE_MONOTONE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE HOLES VERIFIED] %s\n%!" name)source_recursive_holes_theorems;;
