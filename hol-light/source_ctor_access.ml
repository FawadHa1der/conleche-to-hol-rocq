(* Bounded support of actual field spines yields accessibility of the
   concrete indexed operator. The primitive accessibility theorem then
   constructs its closed tuple; no carrier existence axiom is used. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Set_theory_tuple;;
open Set_model_access;;
open Source_hole_spines;;
open Source_guarded_towers;;
open Source_ctor_sums;;
open Source_ctor_operator;;
let SOURCE_CTOR_FITS_AT = new_definition
 `source_ctorFitsAt S cval env phi iws (frame:(num->V)->num->V) fields results x (m:num) idx j fs xs <=>
  source_nthOption(fields m)j=SOME fs /\
  source_spineFit S cval env phi(frame x)fs xs /\
  source_indexValue S cval env phi(iws m)(source_consValues xs(frame x))(source_getDefault(results m)j[])=idx`;;
let SOURCE_CTOR_FIT_ACC = new_definition
 `source_ctorFitAcc S cval env phi w k iws indices frame fields results bound <=>
  !x. c_inTupleSpace(st_core S)w k indices x ==> !m idx j fs xs.
   m<k /\ st_mem S idx(indices m) /\ source_ctorFitsAt S cval env phi iws frame fields results x m idx j fs xs ==>
   ?b g:V->num#V#V. c_subset(st_core S)b bound /\
    (!q. st_mem S q b ==> c_inTup(st_core S)k indices x(g q)) /\
    !y. c_inTupleSpace(st_core S)w k indices y /\
     (!q. st_mem S q b ==> c_inTup(st_core S)k indices y(g q)) ==>
     source_ctorFitsAt S cval env phi iws frame fields results y m idx j fs xs`;;
let SOURCE_FIT_ACC_OPERATOR = prove
 (`!S cval env phi w k iws indices frame fields results bound. SetTheory S /\
   source_ctorFitAcc S cval env phi w k iws indices frame fields results bound ==>
   c_accTuple(st_core S)w k indices k indices
    (source_ctorOperator S cval env phi w iws indices frame fields results)bound`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTOR_FIT_ACC] THEN STRIP_TAC THEN
  REWRITE_TAC[c_accTuple;GSYM st_mem;GSYM st_app] THEN X_GEN_TAC `x:num->V` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`idx:V`;`z:V`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?j fs xs. source_ctorFitsAt S cval env phi iws frame fields results x m idx j fs xs /\
    z=source_injection S w j xs`
   (X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `xs:V list` STRIP_ASSUME_TAC))) THENL
   [UNDISCH_TAC `st_mem S z(st_app S(source_ctorOperator S cval env phi w iws indices frame fields results x m)idx)` THEN
    ASM_SIMP_TAC[SOURCE_OPERATOR_FIBRE;SOURCE_BLOCK_FIBRE_MEMBERS;SOURCE_CTOR_FITS_AT] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:num->V`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL[`m:num`;`idx:V`;`j:num`;`fs:kexpr list`;`xs:V list`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:V`(X_CHOOSE_THEN `g:V->num#V#V` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`b:V`;`g:V->num#V#V`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:num->V` THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctorFitsAt S cval env phi iws frame fields results y m idx j fs xs` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `y:num->V`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `source_ctorFitsAt S cval env phi iws frame fields results y m idx j fs xs` THEN
  REWRITE_TAC[SOURCE_CTOR_FITS_AT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_OPERATOR_FIBRE;SOURCE_BLOCK_FIBRE_MEMBERS] THEN
  MAP_EVERY EXISTS_TAC[`j:num`;`fs:kexpr list`;`xs:V list`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_FIT_ACC_MONO = prove
 (`!S cval env phi w k iws indices frame fields results bound. SetTheory S /\
   source_ctorFitAcc S cval env phi w k iws indices frame fields results bound ==>
   c_monoTuple(st_core S)w k indices(source_ctorOperator S cval env phi w iws indices frame fields results)`,
  MESON_TAC[SOURCE_FIT_ACC_OPERATOR;C_ACCTUPLE_MONO]);;
let SOURCE_FIT_ACC_CLOSED = prove
 (`!S cval env phi w k iws indices frame fields results bound. SetTheory S /\
   (~(w=0) ==> st_mem S bound(st_tg S w)) /\
   source_ctorFitAcc S cval env phi w k iws indices frame fields results bound /\
   (!x m j fs. c_inTupleSpace(st_core S)w k indices x /\ m<k /\
    source_nthOption(fields m)j=SOME fs /\ ~(w=0) ==>
    source_fieldBounds S cval env phi(frame x)w fs) ==>
   ?l. c_isClosedTuple(st_core S)w k indices(source_ctorOperator S cval env phi w iws indices frame fields results)l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC C_ACCW_CLOSED THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY] THEN CONJ_TAC THENL
   [REWRITE_TAC[c_accW] THEN EXISTS_TAC `bound:V` THEN ASM_REWRITE_TAC[GSYM st_mem;GSYM st_tg] THEN
    MATCH_MP_TAC SOURCE_FIT_ACC_OPERATOR THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_OPERATOR_MAPS THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CONSTRUCTOR_ACCESSIBLE = prove
 (`!S cval env phi w k iws indices frame fields results bound m idx j fs xs. SetTheory S /\
   (~(w=0) ==> st_mem S bound(st_tg S w)) /\
   source_ctorFitAcc S cval env phi w k iws indices frame fields results bound /\
   (!x m j fs. c_inTupleSpace(st_core S)w k indices x /\ m<k /\
    source_nthOption(fields m)j=SOME fs /\ ~(w=0) ==>
    source_fieldBounds S cval env phi(frame x)w fs) /\
   m<k /\ st_mem S idx(indices m) /\
   source_ctorFitsAt S cval env phi iws frame fields results
    (source_ctorCarrier S cval env phi w k iws indices frame fields results)m idx j fs xs ==>
   st_mem S(source_injection S w j xs)
    (st_app S(source_ctorCarrier S cval env phi w k iws indices frame fields results m)idx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CONSTRUCTOR_IN_CARRIER THEN EXISTS_TAC `fs:kexpr list` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FIT_ACC_CLOSED THEN EXISTS_TAC `bound:V` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_FIT_ACC_MONO THEN EXISTS_TAC `bound:V` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_OPERATOR_MAPS THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_CTOR_FITS_AT];
    ASM_MESON_TAC[SOURCE_CTOR_FITS_AT];
    ASM_MESON_TAC[SOURCE_CTOR_FITS_AT]]);;
let source_ctor_access_theorems = [
 "SOURCE_FIT_ACC_OPERATOR",SOURCE_FIT_ACC_OPERATOR;
 "SOURCE_FIT_ACC_MONO",SOURCE_FIT_ACC_MONO;
 "SOURCE_FIT_ACC_CLOSED",SOURCE_FIT_ACC_CLOSED;
 "SOURCE_CONSTRUCTOR_ACCESSIBLE",SOURCE_CONSTRUCTOR_ACCESSIBLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR ACCESS VERIFIED] %s\n%!" name)source_ctor_access_theorems;;
