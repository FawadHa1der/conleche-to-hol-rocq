(* Nonrecursive field bounds need only be checked at the concrete empty
   tuple. Syntactic hole independence transports those bounds to every tuple
   used in the least-fixed-point construction. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_tuple;;
open Set_model_access;;
open Source_hole_frames;;
open Source_field_towers;;
open Source_ctor_operator;;
open Source_ctor_access;;
open Source_nonrecursive_fields;;
open Source_nonrecursive_carrier;;
let SOURCE_NO_HOLES_FIELD_BOUNDS = prove
 (`!fs S cval env phi p rho rho' w. source_teleNoHoles p fs /\ source_agreeOff p rho rho' /\
   source_fieldBounds S cval env phi rho w fs ==> source_fieldBounds S cval env phi rho' w fs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_TELE_NO_HOLES;SOURCE_FIELD_BOUNDS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env h phi rho'=interp S cval env h phi rho` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SOURCE_NO_HOLES_READING THEN EXISTS_TAC `p:num->bool` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC[`source_shiftHole p`;`vpush x rho`] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC SOURCE_AGREE_OFF_PUSH THEN ASM_REWRITE_TAC[]]);;
let SOURCE_NONRECURSIVE_SEED_BOUNDS = prove
 (`!S cval env phi w k indices frame fields p. SetTheory S /\
   (!x y. c_inTupleSpace(st_core S)w k indices x /\ c_inTupleSpace(st_core S)w k indices y ==>
    source_agreeOff p(frame x)(frame y)) /\
   (!m j fs. m<k /\ source_nthOption(fields m)j=SOME fs ==> source_teleNoHoles p fs) /\
   (!m j fs. m<k /\ source_nthOption(fields m)j=SOME fs /\ ~(w=0) ==>
    source_fieldBounds S cval env phi(frame(c_emptyTup(st_core S)indices))w fs) ==>
   !x m j fs. c_inTupleSpace(st_core S)w k indices x /\ m<k /\
    source_nthOption(fields m)j=SOME fs /\ ~(w=0) ==> source_fieldBounds S cval env phi(frame x)w fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `c_inTupleSpace(st_core S)w k indices(c_emptyTup(st_core S)indices)` ASSUME_TAC THENL
   [MATCH_MP_TAC C_EMPTYTUP_MEM THEN ASM_REWRITE_TAC[GSYM SET_THEORY];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_NO_HOLES_FIELD_BOUNDS THEN
  MAP_EVERY EXISTS_TAC[`p:num->bool`;`(frame:(num->V)->num->V)(c_emptyTup(st_core S)indices)`] THEN
  ASM_MESON_TAC[]);;
let SOURCE_NONRECURSIVE_SEED_CONSTRUCTOR = prove
 (`!S cval env phi w k iws indices frame fields results p m idx j fs xs. SetTheory S /\
   (!x y. c_inTupleSpace(st_core S)w k indices x /\ c_inTupleSpace(st_core S)w k indices y ==>
    source_agreeOff p(frame x)(frame y)) /\
   (!m j fs. m<k /\ source_nthOption(fields m)j=SOME fs ==>
    source_teleNoHoles p fs /\ ALL(source_noHoles(source_afterHoles p fs))(source_getDefault(results m)j[])) /\
   (!m j fs. m<k /\ source_nthOption(fields m)j=SOME fs /\ ~(w=0) ==>
    source_fieldBounds S cval env phi(frame(c_emptyTup(st_core S)indices))w fs) /\
   m<k /\ st_mem S idx(indices m) /\
   source_ctorFitsAt S cval env phi iws frame fields results
    (source_ctorCarrier S cval env phi w k iws indices frame fields results)m idx j fs xs ==>
   st_mem S(source_injection S w j xs)
    (st_app S(source_ctorCarrier S cval env phi w k iws indices frame fields results m)idx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_NONRECURSIVE_CONSTRUCTOR THEN
  MAP_EVERY EXISTS_TAC[`p:num->bool`;`fs:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_NONRECURSIVE_SEED_BOUNDS THEN EXISTS_TAC `p:num->bool` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;
let source_nonrecursive_bounds_theorems = [
 "SOURCE_NO_HOLES_FIELD_BOUNDS",SOURCE_NO_HOLES_FIELD_BOUNDS;
 "SOURCE_NONRECURSIVE_SEED_BOUNDS",SOURCE_NONRECURSIVE_SEED_BOUNDS;
 "SOURCE_NONRECURSIVE_SEED_CONSTRUCTOR",SOURCE_NONRECURSIVE_SEED_CONSTRUCTOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NONRECURSIVE BOUNDS VERIFIED] %s\n%!" name)source_nonrecursive_bounds_theorems;;
