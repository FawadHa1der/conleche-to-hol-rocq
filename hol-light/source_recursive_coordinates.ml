(* Actual source member-hole occurrences decoded to indexed tuple
   coordinates.  Ill-fitting full argument lists are retained through
   their tuple-independent empty/point behavior, not inverted as indices. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Set_theory_tuple;;
open Set_model_access;;
open Source_hole_spines;;
open Source_hole_closing;;
open Source_hole_application;;
open Source_hole_values;;
open Source_member_holes;;
open Source_field_towers;;
open Source_recursive_fields;;
open Source_recursive_holes;;
let SOURCE_MEMBER_OCCURRENCE = new_definition
 `source_memberOccurrence k (ids:num->kexpr list) i n <=>
   ?m. m<k /\ i=k-1-m /\ n=LENGTH(ids m)`;;
let SOURCE_OCCURRENCE_FIT = new_definition
 `source_occurrenceFit S cval env phi params k ids (occ:num#V list#V) <=>
   source_spineFit S cval env phi params(ids(k-1-FST occ))(FST(SND occ))`;;
let SOURCE_TUPLE_OCCURRENCE = new_definition
 `source_tupleOccurrence S k iws (occ:num#V list#V) =
   (k-1-FST occ,source_tupW S(iws(k-1-FST occ))(FST(SND occ)),SND(SND occ))`;;
let SOURCE_MEMBER_OCCURRENCE_COORDINATE = prove
 (`!k ids occ. source_occAdm(source_memberOccurrence k ids)occ ==>
   ?m. m<k /\ FST occ=k-1-m /\ LENGTH(FST(SND occ))=LENGTH(ids m) /\ k-1-FST occ=m`,
  REWRITE_TAC[SOURCE_OCC_ADM;SOURCE_MEMBER_OCCURRENCE] THEN
  MESON_TAC[SOURCE_HOLE_REVERSE_INDEX]);;
let SOURCE_MEMBER_OCCURRENCE_READING = prove
 (`!S cval env phi params k ids iws indices X occ. SetTheory S /\
   (!m. m<k ==> indices m=source_fieldTower S cval env phi params(iws m)(ids m)) /\
   source_occAdm(source_memberOccurrence k ids)occ /\ source_occurrenceFit S cval env phi params k ids occ ==>
   (source_occHolds S(source_consValues(source_memberHoles S cval env phi params k ids iws X)params)occ <=>
    c_inTup(st_core S)k indices X(source_tupleOccurrence S k iws occ))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`k:num`;`ids:num->kexpr list`;`occ:num#V list#V`] SOURCE_MEMBER_OCCURRENCE_COORDINATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_spineFit S cval env phi params(ids(m:num))(FST(SND(occ:num#V list#V)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OCCURRENCE_FIT];ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S(source_tupW S(iws(m:num))(FST(SND(occ:num#V list#V))))(indices m)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_FIELD_TOWER_MEMBERS] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_OCC_HOLDS;SOURCE_TUPLE_OCCURRENCE;c_inTup;FST;SND] THEN
  ASM_REWRITE_TAC[GSYM st_mem;GSYM st_app] THEN
  ASM_SIMP_TAC[SOURCE_MEMBER_HOLES;SOURCE_CONS_VALUES_SEQ;SOURCE_HOLE_FAMILY_APP]);;
let SOURCE_MEMBER_OCCURRENCE_NOFIT = prove
 (`!S cval env phi params w k ids iws indices X Y occ. SetTheory S /\
   c_inTupleSpace(st_core S)w k indices X /\ c_inTupleSpace(st_core S)w k indices Y /\
   (!m. m<k ==> indices m=source_fieldTower S cval env phi params(iws m)(ids m)) /\
   source_occAdm(source_memberOccurrence k ids)occ /\ ~source_occurrenceFit S cval env phi params k ids occ ==>
   (source_occHolds S(source_consValues(source_memberHoles S cval env phi params k ids iws X)params)occ <=>
    source_occHolds S(source_consValues(source_memberHoles S cval env phi params k ids iws Y)params)occ)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`k:num`;`ids:num->kexpr list`;`occ:num#V list#V`] SOURCE_MEMBER_OCCURRENCE_COORDINATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~source_spineFit S cval env phi params(ids(m:num))(FST(SND(occ:num#V list#V)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OCCURRENCE_FIT];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_OCC_HOLDS] THEN ASM_SIMP_TAC[SOURCE_MEMBER_HOLES;SOURCE_CONS_VALUES_SEQ] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC SOURCE_HOLE_NOFIT THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  X_GEN_TAC `ys:V list` THEN DISCH_TAC THEN
  (MATCH_MP_TAC SOURCE_FAMILY_NONPOINT THEN MAP_EVERY EXISTS_TAC[`w:num`;`k:num`;`indices:num->V`] THEN
   ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SOURCE_FIELD_TOWER_MEMBERS] THEN ASM_MESON_TAC[]));;
let source_recursive_coordinates_theorems = [
 "SOURCE_MEMBER_OCCURRENCE_COORDINATE",SOURCE_MEMBER_OCCURRENCE_COORDINATE;
 "SOURCE_MEMBER_OCCURRENCE_READING",SOURCE_MEMBER_OCCURRENCE_READING;
 "SOURCE_MEMBER_OCCURRENCE_NOFIT",SOURCE_MEMBER_OCCURRENCE_NOFIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE COORDINATES VERIFIED] %s\n%!" name)source_recursive_coordinates_theorems;;
