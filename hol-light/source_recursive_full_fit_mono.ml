(* Accepted recursive row support preserves the entire constructor fit
   at every returned index, not just indices already known to lie in the
   carrier domain. This is stronger than operator accessibility alone. *)
open Con_leche;;
open Source_recursive_operator;;
open Source_recursive_tuple_support;;
open Source_recursive_result_reading;;
open Source_ctor_access;;
open Set_theory_tuple;;
open Set_theory_family;;
open Set_model_access;;
let SOURCE_RECURSIVE_FULL_FIT_MONO = prove
 (`!S cval env phi params w k ids iws indices fields results ord af X Y m idx j fs xs.
   SetTheory S /\
   (!m. m<k ==> indices m=source_fieldTower S cval env phi params(iws m)(ids m)) /\
   source_recursiveRows S cval env phi params w k ids iws indices fields results ord af /\
   c_inTupleSpace(st_core S)w k indices X /\ c_inTupleSpace(st_core S)w k indices Y /\
   c_tupleLe(st_core S)k indices X Y /\ m<k /\
   source_ctorFitsAt S cval env phi iws(source_candidateFrame S cval env phi params k ids iws)fields results X m idx j fs xs ==>
   source_ctorFitsAt S cval env phi iws(source_candidateFrame S cval env phi params k ids iws)fields results Y m idx j fs xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RECURSIVE_ROWS;SOURCE_CTOR_FITS_AT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`m:num`;`j:num`;`fs:kexpr list`]) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`params:num->V`;
   `w:num`;`k:num`;`ids:num->kexpr list`;`iws:num->num`;`indices:num->V`;`fs:kexpr list`;
   `(ord:num->num->num->bool)m j`;`(af:num->num->num->(num->V)->V)m j`;`X:num->V`;`xs:V list`]
    SOURCE_TELESCOPE_TUPLE_SUPPORT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:V`(X_CHOOSE_THEN `g:V->num#V#V`
   (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "transfer"))))) THEN
  SUBGOAL_THEN `source_spineFit S cval env phi(source_candidateFrame S cval env phi params k ids iws Y)fs xs`
   ASSUME_TAC THENL
   [USE_THEN "transfer" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `!q:V. st_mem S q b ==> c_inTup(st_core S)k indices X(g q)` THEN
    UNDISCH_TAC `c_tupleLe(st_core S)k indices X Y` THEN
    REWRITE_TAC[c_tupleLe;c_famLe;c_subset;c_inTup;GSYM st_mem;GSYM st_app] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`params:num->V`;
   `k:num`;`ids:num->kexpr list`;`iws:num->num`;`X:num->V`;`Y:num->V`;`fs:kexpr list`;
   `source_getDefault((results:num->(kexpr list)list)m)j[]`;`xs:V list`;`(iws:num->num)m`]
    SOURCE_RECURSIVE_RESULT_READING) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let source_recursive_full_fit_mono_theorems=["SOURCE_RECURSIVE_FULL_FIT_MONO",SOURCE_RECURSIVE_FULL_FIT_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSIVE FULL FIT MONO VERIFIED] %s\n%!" name)source_recursive_full_fit_mono_theorems;;
