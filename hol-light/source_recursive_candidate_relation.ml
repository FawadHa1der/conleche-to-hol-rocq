(* Candidate frames provide the actual symmetric relation and point-free
   admissible holes used by the recursive accessibility induction.  The
   full-arity application argument retains off-domain empty/point cases. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_types;;
open Set_theory_family;;
open Set_theory_tuple;;
open Source_hole_total;;
open Source_recursive_holes;;
open Source_recursive_fields;;
open Source_recursive_coordinates;;
open Source_recursive_candidate_frames;;
let SOURCE_FAMILY_POINT_FREE = prove
 (`!S w k indices X m idx. SetTheory S /\ ~(w=0) /\
   c_inTupleSpace(st_core S)w k indices X /\ m<k /\ st_mem S idx(indices m) ==>
   ~st_mem S(st_pt S)(st_app S(X m)idx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `c_mem(st_core S)(st_app S(X(m:num))idx)(c_strictU(st_core S)w)` ASSUME_TAC THENL
   [ASM_MESON_TAC[c_inTupleSpace;C_FAMSPACE_APP;SET_THEORY;st_mem;st_app];ALL_TAC] THEN
  ASM_MESON_TAC[C_MEM_STRICTU_POS;C_STRICT;SET_THEORY;st_mem;st_pt]);;
let SOURCE_CANDIDATE_HOLE_POINT_FREE = prove
 (`!S cval env phi params w k ids iws indices X m xs. SetTheory S /\ ~(w=0) /\ m<k /\
   c_inTupleSpace(st_core S)w k indices X /\
   indices m=source_fieldTower S cval env phi params(iws m)(ids m) /\ LENGTH xs=LENGTH(ids m) ==>
   ~st_mem S(st_pt S)(spine_apps S
    (source_holeFamily S cval env phi params(ids m)(\ys. st_app S(X m)(source_tupW S(iws m)ys)))xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~st_mem S(st_pt S)(st_pt S)` ASSUME_TAC THENL
   [REWRITE_TAC[st_mem] THEN MATCH_MP_TAC C_NOT_MEM_SELF THEN ASM_MESON_TAC[SET_THEORY];ALL_TAC] THEN
  MP_TAC(SPECL[`ids(m:num):kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`params:num->V`;`xs:V list`;
   `\ys:V list. st_app S(X(m:num))(source_tupW S(iws m)ys)`]SOURCE_HOLE_FULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FAMILY_POINT_FREE THEN
    MAP_EVERY EXISTS_TAC[`w:num`;`k:num`;`indices:num->V`] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[SOURCE_FIELD_TOWER_MEMBERS] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[ST_NOT_MEM_EMPTY]]);;
let SOURCE_CANDIDATE_REL_SYMM = prove
 (`!S cval env phi params w k ids iws indices rho rho'.
   source_candidateRel S cval env phi params w k ids iws indices rho rho' ==>
   source_candidateRel S cval env phi params w k ids iws indices rho' rho`,
  REWRITE_TAC[SOURCE_CANDIDATE_REL] THEN MESON_TAC[]);;
let SOURCE_CANDIDATE_REL_LEFT_REFL = prove
 (`!S cval env phi params w k ids iws indices rho rho'.
   source_candidateRel S cval env phi params w k ids iws indices rho rho' ==>
   source_candidateRel S cval env phi params w k ids iws indices rho rho`,
  REWRITE_TAC[SOURCE_CANDIDATE_REL] THEN MESON_TAC[]);;
let SOURCE_CANDIDATE_REL_AGREE = prove
 (`!S cval env phi params w k ids iws indices rho rho' ord.
   source_candidateRel S cval env phi params w k ids iws indices rho rho' ==>
   source_telescopeAgree k ord 0 rho rho'`,
  REWRITE_TAC[SOURCE_CANDIDATE_REL] THEN MESON_TAC[SOURCE_CANDIDATE_FRAME_AGREE]);;
let SOURCE_CANDIDATE_REL_POINT_FREE = prove
 (`!S cval env phi params w k ids iws indices. SetTheory S /\ ~(w=0) /\
   (!m. m<k ==> indices m=source_fieldTower S cval env phi params(iws m)(ids m)) ==>
   source_occPtFree S(source_memberOccurrence k ids)
    (source_candidateRel S cval env phi params w k ids iws indices)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_OCC_PT_FREE;SOURCE_CANDIDATE_REL] THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho0:num->V`] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:num->V`(X_CHOOSE_THEN `Y:num->V` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`vs:V list`] THEN REWRITE_TAC[SOURCE_MEMBER_OCCURRENCE] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_CANDIDATE_FRAME] THEN
  ASM_SIMP_TAC[SOURCE_MEMBER_HOLES;SOURCE_CONS_VALUES_SEQ] THEN
  MATCH_MP_TAC SOURCE_CANDIDATE_HOLE_POINT_FREE THEN
  MAP_EVERY EXISTS_TAC[`w:num`;`k:num`;`indices:num->V`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;
let source_recursive_candidate_relation_theorems = [
 "SOURCE_FAMILY_POINT_FREE",SOURCE_FAMILY_POINT_FREE;
 "SOURCE_CANDIDATE_HOLE_POINT_FREE",SOURCE_CANDIDATE_HOLE_POINT_FREE;
 "SOURCE_CANDIDATE_REL_SYMM",SOURCE_CANDIDATE_REL_SYMM;
 "SOURCE_CANDIDATE_REL_LEFT_REFL",SOURCE_CANDIDATE_REL_LEFT_REFL;
 "SOURCE_CANDIDATE_REL_AGREE",SOURCE_CANDIDATE_REL_AGREE;
 "SOURCE_CANDIDATE_REL_POINT_FREE",SOURCE_CANDIDATE_REL_POINT_FREE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE CANDIDATE RELATION VERIFIED] %s\n%!" name)source_recursive_candidate_relation_theorems;;
