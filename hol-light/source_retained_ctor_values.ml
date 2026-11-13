(* Curried constructor values use the unchanged prior normalized domains;
   exact retained-name readings relate them to the checking model. *)
open Con_leche;;
open Source_return_reading;;
let SOURCE_HOLE_FAMILY_RETAINED = prove
 (`!fs S cval env next out phi rho g.
   source_retainedNames cval env next out /\ ALL(source_constsResolve env)fs ==>
   source_holeFamily S next out phi rho fs g=source_holeFamily S cval env phi rho fs g`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_HOLE_FAMILY];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_HOLE_FAMILY;SOURCE_RESOLVED_INTERP] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_RETAINED_HOLE_FAMILY_TYPE_MEMBER = prove
 (`!fs S cval env next out phi rho body g.
   SetTheory S /\ source_retainedNames cval env next out /\ ALL(source_constsResolve env)fs /\
   GradedDenoted S next out(source_mkPis fs body)phi rho /\
   (!xs. source_spineFit S cval env phi rho fs xs ==>
     st_mem S(g xs)(interp S next out body phi(source_consValues xs rho))) ==>
   st_mem S(source_holeFamily S cval env phi rho fs g)(interp S next out(source_mkPis fs body)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_holeFamily S next out phi rho fs g=source_holeFamily S cval env phi rho fs g` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_HOLE_FAMILY_RETAINED THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `source_holeFamily S next out phi rho fs g=source_holeFamily S cval env phi rho fs g`)] THEN
  MATCH_MP_TAC SOURCE_HOLE_FAMILY_TYPE_MEMBER THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_RESOLVED_SPINE_FIT]);;
let source_retained_ctor_values_theorems=[
 "SOURCE_HOLE_FAMILY_RETAINED",SOURCE_HOLE_FAMILY_RETAINED;
 "SOURCE_RETAINED_HOLE_FAMILY_TYPE_MEMBER",SOURCE_RETAINED_HOLE_FAMILY_TYPE_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RETAINED CTOR VALUES VERIFIED] %s\n%!" name)source_retained_ctor_values_theorems;;
