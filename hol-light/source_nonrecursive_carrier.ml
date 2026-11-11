(* A constructor with syntactically nonrecursive fields has a concrete LFP
   carrier. Its closure is derived from empty support, not assumed. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_universe;;
open Set_theory_tuple;;
open Source_guarded_types;;
open Source_ctor_operator;;
open Source_ctor_access;;
open Source_nonrecursive_fields;;
let SOURCE_NONRECURSIVE_CLOSED = prove
 (`!S cval env phi w k iws indices frame fields results p. SetTheory S /\
   (!x y. c_inTupleSpace(st_core S)w k indices x /\ c_inTupleSpace(st_core S)w k indices y ==>
    source_agreeOff p(frame x)(frame y)) /\
   (!m j fs. m<k /\ source_nthOption(fields m)j=SOME fs ==>
    source_teleNoHoles p fs /\ ALL(source_noHoles(source_afterHoles p fs))(source_getDefault(results m)j[])) /\
   (!x m j fs. c_inTupleSpace(st_core S)w k indices x /\ m<k /\
    source_nthOption(fields m)j=SOME fs /\ ~(w=0) ==>
    source_fieldBounds S cval env phi(frame x)w fs) ==>
   ?l. c_isClosedTuple(st_core S)w k indices(source_ctorOperator S cval env phi w iws indices frame fields results)l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_FIT_ACC_CLOSED THEN
  EXISTS_TAC `st_empty S` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[st_empty] THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_TRUTH_BOUND THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_NO_HOLES_FIT_ACC THEN EXISTS_TAC `p:num->bool` THEN ASM_REWRITE_TAC[]]);;
let SOURCE_NONRECURSIVE_CONSTRUCTOR = prove
 (`!S cval env phi w k iws indices frame fields results p m idx j fs xs. SetTheory S /\
   (!x y. c_inTupleSpace(st_core S)w k indices x /\ c_inTupleSpace(st_core S)w k indices y ==>
    source_agreeOff p(frame x)(frame y)) /\
   (!m j fs. m<k /\ source_nthOption(fields m)j=SOME fs ==>
    source_teleNoHoles p fs /\ ALL(source_noHoles(source_afterHoles p fs))(source_getDefault(results m)j[])) /\
   (!x m j fs. c_inTupleSpace(st_core S)w k indices x /\ m<k /\
    source_nthOption(fields m)j=SOME fs /\ ~(w=0) ==>
    source_fieldBounds S cval env phi(frame x)w fs) /\
   m<k /\ st_mem S idx(indices m) /\
   source_ctorFitsAt S cval env phi iws frame fields results
    (source_ctorCarrier S cval env phi w k iws indices frame fields results)m idx j fs xs ==>
   st_mem S(source_injection S w j xs)
    (st_app S(source_ctorCarrier S cval env phi w k iws indices frame fields results m)idx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CONSTRUCTOR_ACCESSIBLE THEN
  MAP_EVERY EXISTS_TAC[`st_empty S`;`fs:kexpr list`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[st_empty] THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_TRUTH_BOUND THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_NO_HOLES_FIT_ACC THEN EXISTS_TAC `p:num->bool` THEN ASM_REWRITE_TAC[]]);;
let source_nonrecursive_carrier_theorems = [
 "SOURCE_NONRECURSIVE_CLOSED",SOURCE_NONRECURSIVE_CLOSED;
 "SOURCE_NONRECURSIVE_CONSTRUCTOR",SOURCE_NONRECURSIVE_CONSTRUCTOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NONRECURSIVE CARRIER VERIFIED] %s\n%!" name)source_nonrecursive_carrier_theorems;;
