(* Unused raw telescope slots may change without changing either the value
   or the grading of a generated field type. This is needed for erased majors. *)
open Con_leche;;
open Spine_model;;
open Source_syntax;;
open Source_defeq_body;;
open Source_nest_syntax;;
open Source_hole_frames;;
open Source_recursive_unused_reading;;
let SOURCE_RAW_UNUSED_NO_HOLES = prove
 (`!e p. ~source_hasFvar e /\ (!i. p i ==> ~source_hasLooseBVar i e) ==>
   source_noHoles p e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_HAS_FVAR] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`e:kexpr`;`0`;`0`;`p:num->bool`]SOURCE_UNUSED_CLOSED_HOLES) THEN
  ASM_SIMP_TAC[SOURCE_CLOSE_NO_FVARS]);;
let SOURCE_NO_HOLES_GRADED = prove
 (`!e S cval env phi p rho rho'. source_noHoles p e /\ source_agreeOff p rho rho' ==>
   (GradedDenoted S cval env e phi rho <=> GradedDenoted S cval env e phi rho')`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[GradedDenoted];REWRITE_TAC[SOURCE_NO_HOLES];
    REWRITE_TAC[GradedDenoted];REWRITE_TAC[GradedDenoted];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NO_HOLES] THEN STRIP_TAC THEN
    SUBGOAL_THEN `interp S cval env a0 phi rho=interp S cval env a0 phi rho' /\
      interp S cval env a1 phi rho=interp S cval env a1 phi rho'` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SOURCE_NO_HOLES_READING THEN EXISTS_TAC `p:num->bool` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[GradedDenoted] THEN ASM_MESON_TAC[];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NO_HOLES] THEN STRIP_TAC THEN
    SUBGOAL_THEN `interp S cval env a0 phi rho=interp S cval env a0 phi rho' /\
      !x. interp S cval env a1 phi(vpush x rho)=interp S cval env a1 phi(vpush x rho')`
      STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SOURCE_NO_HOLES_READING THEN EXISTS_TAC `p:num->bool` THEN ASM_REWRITE_TAC[];
        GEN_TAC THEN MATCH_MP_TAC SOURCE_NO_HOLES_READING THEN EXISTS_TAC `source_shiftHole p` THEN ASM_SIMP_TAC[SOURCE_AGREE_OFF_PUSH]];ALL_TAC] THEN
    ASM_REWRITE_TAC[GradedDenoted] THEN ASM_MESON_TAC[SOURCE_AGREE_OFF_PUSH];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NO_HOLES] THEN STRIP_TAC THEN
    SUBGOAL_THEN `interp S cval env a0 phi rho=interp S cval env a0 phi rho' /\
      !x. interp S cval env a1 phi(vpush x rho)=interp S cval env a1 phi(vpush x rho')`
      STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SOURCE_NO_HOLES_READING THEN EXISTS_TAC `p:num->bool` THEN ASM_REWRITE_TAC[];
        GEN_TAC THEN MATCH_MP_TAC SOURCE_NO_HOLES_READING THEN EXISTS_TAC `source_shiftHole p` THEN ASM_SIMP_TAC[SOURCE_AGREE_OFF_PUSH]];ALL_TAC] THEN
    ASM_REWRITE_TAC[GradedDenoted] THEN ASM_MESON_TAC[SOURCE_AGREE_OFF_PUSH];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NO_HOLES] THEN STRIP_TAC THEN
    SUBGOAL_THEN `interp S cval env a1 phi rho=interp S cval env a1 phi rho'` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_NO_HOLES_READING THEN EXISTS_TAC `p:num->bool` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[GradedDenoted] THEN ASM_MESON_TAC[SOURCE_AGREE_OFF_PUSH];
    REWRITE_TAC[GradedDenoted];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NO_HOLES] THEN STRIP_TAC THEN
    REWRITE_TAC[GradedDenoted] THEN ASM_MESON_TAC[]]);;
let SOURCE_RAW_UNUSED_READING_GRADED = prove
 (`!S cval env phi e p rho rho'.
   ~source_hasFvar e /\ (!i. p i ==> ~source_hasLooseBVar i e) /\ source_agreeOff p rho rho' ==>
   interp S cval env e phi rho=interp S cval env e phi rho' /\
   (GradedDenoted S cval env e phi rho <=> GradedDenoted S cval env e phi rho')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_noHoles p e` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RAW_UNUSED_NO_HOLES THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NO_HOLES_READING;MATCH_MP_TAC SOURCE_NO_HOLES_GRADED] THEN
  EXISTS_TAC `p:num->bool` THEN ASM_REWRITE_TAC[]);;
let source_projection_unused_reading_theorems=[
 "SOURCE_RAW_UNUSED_NO_HOLES",SOURCE_RAW_UNUSED_NO_HOLES;
 "SOURCE_NO_HOLES_GRADED",SOURCE_NO_HOLES_GRADED;
 "SOURCE_RAW_UNUSED_READING_GRADED",SOURCE_RAW_UNUSED_READING_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION UNUSED READING VERIFIED] %s\n%!" name)source_projection_unused_reading_theorems;;
