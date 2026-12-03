(* Grading of a bounded generated reading ignores values below its actual
   prefix, just as its interpretation does. *)
open Con_leche;;
open Source_prefix_reading_base;;
let SOURCE_GRADED_BOUND_AGREE = prove
 (`!e k S cval env phi rho1 rho2.
   looseBVarsBounded k e /\ (!i. i<k ==> rho1 i=rho2 i) ==>
   (GradedDenoted S cval env e phi rho1 <=> GradedDenoted S cval env e phi rho2)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[looseBVarsBounded] THEN REPEAT STRIP_TAC THEN
  (SUBGOAL_THEN `!x i. i<SUC k ==> vpush x rho1 i=vpush x rho2 i` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC VPUSH_EXT_LT THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `!a. looseBVarsBounded k a ==> interp S cval env a phi rho1=interp S cval env a phi rho2` ASSUME_TAC THENL
   [ASM_MESON_TAC[INTERP_CLOSED];ALL_TAC] THEN
  SUBGOAL_THEN `!a x. looseBVarsBounded(SUC k)a ==>
    interp S cval env a phi(vpush x rho1)=interp S cval env a phi(vpush x rho2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[INTERP_CLOSED];ALL_TAC] THEN
  ASM_SIMP_TAC[GradedDenoted] THEN ASM_MESON_TAC[]));;
let SOURCE_PREFIX_READING_GRADED = prove
 (`!e values S cval env phi rho base.
   source_fvarRange e<=LENGTH(values:V list) /\ source_bvarBound e=0 ==>
   (GradedDenoted S cval env(source_readAt(LENGTH values)e)phi(source_consValues values rho) <=>
    GradedDenoted S cval env(source_readAt(LENGTH values)e)phi(source_consValues values base))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_GRADED_BOUND_AGREE THEN
  EXISTS_TAC `LENGTH(values:V list)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_BOUND_LEGACY THEN
    MP_TAC(SPECL[`e:kexpr`;`LENGTH(values:V list)`;`0`]SOURCE_CLOSE_READING_BOUNDS) THEN
    ASM_REWRITE_TAC[LE_REFL;ADD_CLAUSES;GSYM SOURCE_READ_AT];
    MP_TAC(SPECL[`values:V list`;`0`;`rho:num->V`;`base:num->V`]SOURCE_CONS_AGREE_BELOW) THEN
    REWRITE_TAC[LT;ADD_CLAUSES]]);;
let source_prefix_reading_grading_theorems=["SOURCE_GRADED_BOUND_AGREE",SOURCE_GRADED_BOUND_AGREE;
 "SOURCE_PREFIX_READING_GRADED",SOURCE_PREFIX_READING_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PREFIX READING GRADING VERIFIED] %s\n%!" name)source_prefix_reading_grading_theorems;;
