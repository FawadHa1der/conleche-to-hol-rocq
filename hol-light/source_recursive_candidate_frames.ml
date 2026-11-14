(* The concrete member-hole frame relates arbitrary indexed candidates.
   Its outer parameter valuation stays fixed, so the uniform telescope
   bound can be evaluated once at the actual empty candidate. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_tuple;;
open Set_model_access;;
open Source_hole_assignments;;
open Source_recursive_telescope_bounds;;
open Source_recursive_coordinates;;
let SOURCE_CANDIDATE_FRAME = new_definition
 `source_candidateFrame S cval env phi params k ids iws X =
   source_consValues(source_memberHoles S cval env phi params k ids iws X)params`;;
let SOURCE_CANDIDATE_REL = new_definition
 `source_candidateRel S cval env phi params w k ids iws indices rho rho' <=>
   ?X Y. c_inTupleSpace(st_core S)w k indices X /\ c_inTupleSpace(st_core S)w k indices Y /\
     rho=source_candidateFrame S cval env phi params k ids iws X /\
     rho'=source_candidateFrame S cval env phi params k ids iws Y`;;
let SOURCE_CANDIDATE_REL_FRAMES = prove
 (`!S cval env phi params w k ids iws indices X Y.
   c_inTupleSpace(st_core S)w k indices X /\ c_inTupleSpace(st_core S)w k indices Y ==>
   source_candidateRel S cval env phi params w k ids iws indices
     (source_candidateFrame S cval env phi params k ids iws X)
     (source_candidateFrame S cval env phi params k ids iws Y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_CANDIDATE_REL] THEN
  MAP_EVERY EXISTS_TAC[`X:num->V`;`Y:num->V`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_CANDIDATE_FRAME_AGREE = prove
 (`!S cval env phi params k ids iws X Y ord.
   source_telescopeAgree k ord 0(source_candidateFrame S cval env phi params k ids iws X)
     (source_candidateFrame S cval env phi params k ids iws Y)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL[`0`;`k:num`;`source_memberHoles S cval env phi params k ids iws X`;
    `source_memberHoles S cval env phi params k ids iws Y`;`params:num->V`]SOURCE_PUSHED_HOLES_AGREE) THEN
  REWRITE_TAC[SOURCE_MEMBER_HOLES_LENGTH;SOURCE_CLOSED_HOLES_PREFIX;SOURCE_AGREE_OFF;
    SOURCE_TELESCOPE_AGREE;ADD_CLAUSES;LT;GSYM NOT_LT;SOURCE_CANDIDATE_FRAME] THEN MESON_TAC[]);;
let SOURCE_CANDIDATE_BOUND_FIXED = prove
 (`!S cval env phi params w k ids iws indices X fs ord af. SetTheory S /\
   (!n s s'. source_telescopeAgree k ord n s s' ==> af n s=af n s') /\
   source_ordinaryReadings S cval env phi k ord 0 fs ==>
   source_telescopeBound S cval env phi w ord af fs 0(source_candidateFrame S cval env phi params k ids iws X)=
   source_telescopeBound S cval env phi w ord af fs 0
     (source_candidateFrame S cval env phi params k ids iws(c_emptyTup(st_core S)indices))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_TELESCOPE_BOUND_AGREE THEN
  EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[SOURCE_CANDIDATE_FRAME_AGREE]);;
let source_recursive_candidate_frames_theorems = [
 "SOURCE_CANDIDATE_REL_FRAMES",SOURCE_CANDIDATE_REL_FRAMES;
 "SOURCE_CANDIDATE_FRAME_AGREE",SOURCE_CANDIDATE_FRAME_AGREE;
 "SOURCE_CANDIDATE_BOUND_FIXED",SOURCE_CANDIDATE_BOUND_FIXED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE CANDIDATE FRAMES VERIFIED] %s\n%!" name)source_recursive_candidate_frames_theorems;;
