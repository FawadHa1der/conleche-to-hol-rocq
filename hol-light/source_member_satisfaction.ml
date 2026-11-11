(* A candidate in the primitive family space inhabits the exact stored
   member annotation after actual source parameter specialization. *)
open Con_leche;;
open Set_theory_family;;
open Set_theory_tuple;;
open Source_hole_values;;
open Source_tuple_values;;
open Source_field_towers;;
open Source_member_holes;;
open Source_parameter_specialization;;
let SOURCE_CANDIDATE_HOLE_MEMBER = prove
 (`!S cval env phi rho w k ids iws X m s.
   SetTheory S /\ m<k /\ Level_eval phi s=w /\
   GradedDenoted S cval env(source_mkPis((ids:num->kexpr list)m)(ESort s))phi rho /\
   c_inTupleSpace(st_core S)w k(\j. source_fieldTower S cval env phi rho(iws j)(ids j))X ==>
   st_mem S(source_holeFamily S cval env phi rho(ids m)(\ys. st_app S(X m)(source_tupW S(iws m)ys)))
    (interp S cval env(source_mkPis((ids:num->kexpr list)m)(ESort s))phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_HOLE_FAMILY_TYPE_MEMBER THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `xs:V list` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[interp;st_mem;st_typeU;st_univ;st_app] THEN
  MATCH_MP_TAC C_FAMSPACE_APP_TYU THEN EXISTS_TAC `source_fieldTower S cval env phi rho((iws:num->num)m)((ids:num->kexpr list)m)` THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[c_inTupleSpace];
    REWRITE_TAC[GSYM st_mem] THEN ASM_SIMP_TAC[SOURCE_FIELD_TOWER_MEMBERS] THEN
    EXISTS_TAC `xs:V list` THEN ASM_REWRITE_TAC[]]);;
let SOURCE_SPECIALIZED_MEMBER_HOLE = prove
 (`!vars cty ty n opened tail fs ids s S cval env phi base values w k iws X m.
   source_boundVariables vars /\ LENGTH vars=n /\ source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_openPisAtFvars n cty 0=SOME(opened,tail) /\
   source_stripPis n cty=SOME(fs,source_mkPis((ids:num->kexpr list)m)(ESort s)) /\ source_instPisWith vars cty=SOME ty /\
   source_gradedTy S cval env phi base cty /\ source_spineFit S cval env phi base fs values /\
   SetTheory S /\ m<k /\ Level_eval phi s=w /\
   c_inTupleSpace(st_core S)w k(\j. source_fieldTower S cval env phi(source_consValues values base)(iws j)(ids j))X ==>
   source_gradedTy S cval env phi(source_consValues values base)(source_readAt n ty) /\
   st_mem S(source_holeFamily S cval env phi(source_consValues values base)(ids m)
     (\ys. st_app S(X m)(source_tupW S(iws m)ys)))
    (interp S cval env(source_readAt n ty)phi(source_consValues values base))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readAt n ty=source_mkPis((ids:num->kexpr list)m)(ESort s)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPECIALIZED_PARAMETER_READING];ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S cval env phi(source_consValues values base)(source_readAt n ty)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPECIALIZED_PARAMETER_TYPE];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CANDIDATE_HOLE_MEMBER THEN
  MAP_EVERY EXISTS_TAC[`w:num`;`k:num`] THEN ASM_MESON_TAC[SOURCE_GRADEDTY]);;
let source_member_satisfaction_theorems = [
 "SOURCE_CANDIDATE_HOLE_MEMBER",SOURCE_CANDIDATE_HOLE_MEMBER;
 "SOURCE_SPECIALIZED_MEMBER_HOLE",SOURCE_SPECIALIZED_MEMBER_HOLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE MEMBER SATISFACTION VERIFIED] %s\n%!" name)source_member_satisfaction_theorems;;
