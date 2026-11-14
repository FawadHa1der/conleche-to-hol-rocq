(* The positivity invariants yield the actual closed tuple and constructor
   accessibility. No carrier witness or monotonicity premise is added. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_tuple;;
open Set_model_access;;
open Source_recursive_operator;;
let SOURCE_TELE_ACC_BOUNDS = prove
 (`!fs S cval env phi w af l q r rho.
   source_teleAcc S cval env phi w af l q r fs /\ r rho rho /\ ~(w=0) ==>
   source_fieldBounds S cval env phi rho w fs`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_FIELD_BOUNDS];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "tail_bound") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_TELE_ACC;SOURCE_FIELD_BOUNDS] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_SMALL_AT];
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    USE_THEN "tail_bound" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC[`af:num->(num->V)->V`;`SUC l`;`source_shiftOcc q`;
      `source_underBoth S cval env phi r h`] THEN
    ASM_REWRITE_TAC[SOURCE_UNDER_BOTH] THEN
    MAP_EVERY EXISTS_TAC[`x:V`;`rho:num->V`;`rho:num->V`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_RECURSIVE_OPERATOR_MAPS = prove
 (`!S cval env phi params w k ids iws indices fields results ord af. SetTheory S /\
   source_recursiveRows S cval env phi params w k ids iws indices fields results ord af ==>
   c_mapsTuple(st_core S)w k indices
    (source_ctorOperator S cval env phi w iws indices
     (source_candidateFrame S cval env phi params k ids iws)fields results)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RECURSIVE_ROWS] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_OPERATOR_MAPS THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC[`X:num->V`;`m:num`;`j:num`;`fs:kexpr list`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`m:num`;`j:num`;`fs:kexpr list`]) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_TELE_ACC_BOUNDS THEN
  MAP_EVERY EXISTS_TAC[`(af:num->num->num->(num->V)->V)m j`;`0`;`source_memberOccurrence k ids`;
    `source_candidateRel S cval env phi params w k ids iws indices`] THEN
  ASM_SIMP_TAC[SOURCE_CANDIDATE_REL_FRAMES]);;
let SOURCE_RECURSIVE_CLOSED = prove
 (`!S cval env phi params w k ids iws indices fields results ord af. SetTheory S /\
   (!m. m<k ==> indices m=source_fieldTower S cval env phi params(iws m)(ids m)) /\
   source_recursiveRows S cval env phi params w k ids iws indices fields results ord af ==>
   ?l. c_isClosedTuple(st_core S)w k indices
    (source_ctorOperator S cval env phi w iws indices
     (source_candidateFrame S cval env phi params k ids iws)fields results)l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC C_ACCW_CLOSED THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY] THEN CONJ_TAC THENL
   [REWRITE_TAC[c_accW] THEN
    EXISTS_TAC `source_recursiveOperatorBound S cval env phi params w k ids iws indices fields ord af` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM st_mem;GSYM st_tg;GSYM SOURCE_SMALL_AT] THEN
      MATCH_MP_TAC SOURCE_RECURSIVE_OPERATOR_BOUND_SMALL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_FIT_ACC_OPERATOR THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SOURCE_RECURSIVE_FIT_ACC THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC SOURCE_RECURSIVE_OPERATOR_MAPS THEN
    MAP_EVERY EXISTS_TAC[`ord:num->num->num->bool`;`af:num->num->num->(num->V)->V`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_RECURSIVE_CONSTRUCTOR = prove
 (`!S cval env phi params w k ids iws indices fields results ord af m idx j fs xs. SetTheory S /\
   (!m. m<k ==> indices m=source_fieldTower S cval env phi params(iws m)(ids m)) /\
   source_recursiveRows S cval env phi params w k ids iws indices fields results ord af /\
   m<k /\ st_mem S idx(indices m) /\
   source_ctorFitsAt S cval env phi iws (source_candidateFrame S cval env phi params k ids iws)fields results
    (source_ctorCarrier S cval env phi w k iws indices
      (source_candidateFrame S cval env phi params k ids iws)fields results)m idx j fs xs ==>
   st_mem S(source_injection S w j xs)
    (st_app S(source_ctorCarrier S cval env phi w k iws indices
      (source_candidateFrame S cval env phi params k ids iws)fields results m)idx)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTOR_FITS_AT] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CONSTRUCTOR_IN_CARRIER THEN EXISTS_TAC `fs:kexpr list` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RECURSIVE_CLOSED;
    MATCH_MP_TAC SOURCE_RECURSIVE_OPERATOR_MONO;
    MATCH_MP_TAC SOURCE_RECURSIVE_OPERATOR_MAPS] THEN
  MAP_EVERY EXISTS_TAC[`ord:num->num->num->bool`;`af:num->num->num->(num->V)->V`] THEN ASM_REWRITE_TAC[]);;
let source_recursive_carrier_theorems = [
 "SOURCE_TELE_ACC_BOUNDS",SOURCE_TELE_ACC_BOUNDS;
 "SOURCE_RECURSIVE_OPERATOR_MAPS",SOURCE_RECURSIVE_OPERATOR_MAPS;
 "SOURCE_RECURSIVE_CLOSED",SOURCE_RECURSIVE_CLOSED;
 "SOURCE_RECURSIVE_CONSTRUCTOR",SOURCE_RECURSIVE_CONSTRUCTOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE CARRIER VERIFIED] %s\n%!" name)source_recursive_carrier_theorems;;
