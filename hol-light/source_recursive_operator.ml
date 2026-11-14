(* Accessibility of the actual constructor operator from the per-field
   positivity invariants. The constructor and result tables are unchanged;
   the fixed support set is constructed from their finite positions. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Set_theory_tuple;;
open Set_model_access;;
open Source_ctor_access;;
open Source_recursive_result_reading;;
open Source_recursive_operator_bound;;
let SOURCE_RECURSIVE_ROWS = new_definition
 `source_recursiveRows S cval env phi params w k ids iws indices fields results ord af <=>
   !m j fs. m<k /\ source_nthOption(fields m)j=SOME fs ==>
    (!n s s'. source_telescopeAgree k(ord m j)n s s' ==> af m j n s=af m j n s') /\
    source_ordinaryReadings S cval env phi k(ord m j)0 fs /\
    source_teleAcc S cval env phi w(af m j)0(source_memberOccurrence k ids)
     (source_candidateRel S cval env phi params w k ids iws indices)fs /\
    ALL(source_noHoles(source_afterHoles(\i. i<k)fs))(source_getDefault(results m)j[])`;;
let SOURCE_RECURSIVE_FIT_ACC = prove
 (`!S cval env phi params w k ids iws indices fields results ord af. SetTheory S /\
   (!m. m<k ==> indices m=source_fieldTower S cval env phi params(iws m)(ids m)) /\
   source_recursiveRows S cval env phi params w k ids iws indices fields results ord af ==>
   source_ctorFitAcc S cval env phi w k iws indices
    (source_candidateFrame S cval env phi params k ids iws)fields results
    (source_recursiveOperatorBound S cval env phi params w k ids iws indices fields ord af)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RECURSIVE_ROWS] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_CTOR_FIT_ACC] THEN X_GEN_TAC `X:num->V` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`idx:V`;`j:num`;`fs:kexpr list`;`xs:V list`] THEN
  REWRITE_TAC[SOURCE_CTOR_FITS_AT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`m:num`;`j:num`;`fs:kexpr list`]) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`params:num->V`;
    `w:num`;`k:num`;`ids:num->kexpr list`;`iws:num->num`;`indices:num->V`;`fs:kexpr list`;
    `(ord:num->num->num->bool)m j`;`(af:num->num->num->(num->V)->V)m j`;`X:num->V`;`xs:V list`]
      SOURCE_TELESCOPE_TUPLE_SUPPORT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:V`(X_CHOOSE_THEN `g:V->num#V#V`
    (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "tuple_transfer"))))) THEN
  MAP_EVERY EXISTS_TAC[`b:V`;`g:V->num#V#V`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC C_SUBSET_TRANS THEN
    EXISTS_TAC `source_candidateBound S cval env phi params w k ids iws indices fs((ord:num->num->num->bool)m j)((af:num->num->num->(num->V)->V)m j)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_RECURSIVE_OPERATOR_BOUND_CONTAINS THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `Y:num->V` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "tuple_transfer" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`params:num->V`;
        `k:num`;`ids:num->kexpr list`;`iws:num->num`;`X:num->V`;`Y:num->V`;`fs:kexpr list`;
        `source_getDefault((results:num->(kexpr list)list)m)j[]`;`xs:V list`;`(iws:num->num)m`]
         SOURCE_RECURSIVE_RESULT_READING) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]]]);;
let SOURCE_RECURSIVE_OPERATOR_MONO = prove
 (`!S cval env phi params w k ids iws indices fields results ord af. SetTheory S /\
   (!m. m<k ==> indices m=source_fieldTower S cval env phi params(iws m)(ids m)) /\
   source_recursiveRows S cval env phi params w k ids iws indices fields results ord af ==>
   c_monoTuple(st_core S)w k indices
    (source_ctorOperator S cval env phi w iws indices
      (source_candidateFrame S cval env phi params k ids iws)fields results)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_FIT_ACC_MONO THEN
  EXISTS_TAC `source_recursiveOperatorBound S cval env phi params w k ids iws indices fields ord af` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_RECURSIVE_FIT_ACC THEN ASM_REWRITE_TAC[]);;
let source_recursive_operator_theorems = [
 "SOURCE_RECURSIVE_FIT_ACC",SOURCE_RECURSIVE_FIT_ACC;
 "SOURCE_RECURSIVE_OPERATOR_MONO",SOURCE_RECURSIVE_OPERATOR_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE OPERATOR VERIFIED] %s\n%!" name)source_recursive_operator_theorems;;
