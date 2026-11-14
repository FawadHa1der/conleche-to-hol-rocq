(* A field support may mention a fully applied hole at ill-fitting indices.
   Keep only genuine indexed coordinates; the other occurrences have the
   same empty/proof-point reading for every candidate and need no support. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Set_theory_tuple;;
open Set_model_access;;
open Source_recursive_coordinates;;
let SOURCE_COORDINATE_SUPPORT = new_definition
 `source_coordinateSupport S cval env phi params k ids b g =
   c_sep(st_core S)b(\j. source_occurrenceFit S cval env phi params k ids(g j))`;;
let SOURCE_COORDINATE_SUPPORT_SUBSET = prove
 (`!S cval env phi params k ids b g. SetTheory S ==>
   c_subset(st_core S)(source_coordinateSupport S cval env phi params k ids b g)b`,
  REWRITE_TAC[SOURCE_COORDINATE_SUPPORT] THEN SIMP_TAC[C_SEP_SUBSET;GSYM SET_THEORY]);;
let SOURCE_COORDINATE_SUPPORT_HELD = prove
 (`!S cval env phi params k ids iws indices X b g. SetTheory S /\
   (!m. m<k ==> indices m=source_fieldTower S cval env phi params(iws m)(ids m)) /\
   (!j. st_mem S j b ==> source_occAdm(source_memberOccurrence k ids)(g j) /\
     source_occHolds S(source_consValues(source_memberHoles S cval env phi params k ids iws X)params)(g j)) ==>
   !j. st_mem S j(source_coordinateSupport S cval env phi params k ids b g) ==>
     c_inTup(st_core S)k indices X(source_tupleOccurrence S k iws(g j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:V` THEN
  ASM_SIMP_TAC[SOURCE_COORDINATE_SUPPORT;st_mem;C_MEM_SEP;GSYM SET_THEORY] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`params:num->V`;
    `k:num`;`ids:num->kexpr list`;`iws:num->num`;`indices:num->V`;`X:num->V`;`(g:V->num#V list#V)j`]
    SOURCE_MEMBER_OCCURRENCE_READING) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[st_mem]);;
let SOURCE_COORDINATE_SUPPORT_TRANSFER = prove
 (`!S cval env phi params w k ids iws indices X Y b g. SetTheory S /\
   c_inTupleSpace(st_core S)w k indices X /\ c_inTupleSpace(st_core S)w k indices Y /\
   (!m. m<k ==> indices m=source_fieldTower S cval env phi params(iws m)(ids m)) /\
   (!j. st_mem S j b ==> source_occAdm(source_memberOccurrence k ids)(g j) /\
     source_occHolds S(source_consValues(source_memberHoles S cval env phi params k ids iws X)params)(g j)) /\
   (!j. st_mem S j(source_coordinateSupport S cval env phi params k ids b g) ==>
     c_inTup(st_core S)k indices Y(source_tupleOccurrence S k iws(g j))) ==>
   !j. st_mem S j b ==>
     source_occHolds S(source_consValues(source_memberHoles S cval env phi params k ids iws Y)params)(g j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_occAdm(source_memberOccurrence k ids)((g:V->num#V list#V)j) /\
    source_occHolds S(source_consValues(source_memberHoles S cval env phi params k ids iws X)params)(g j)`
    STRIP_ASSUME_TAC THENL [UNDISCH_TAC `!j. st_mem S j b ==> source_occAdm(source_memberOccurrence k ids)((g:V->num#V list#V)j) /\ source_occHolds S(source_consValues(source_memberHoles S cval env phi params k ids iws X)params)(g j)` THEN DISCH_THEN(MP_TAC o SPEC `j:V`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_CASES_TAC `source_occurrenceFit S cval env phi params k ids((g:V->num#V list#V)j)` THENL
   [SUBGOAL_THEN `st_mem S j(source_coordinateSupport S cval env phi params k ids b g)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SOURCE_COORDINATE_SUPPORT;st_mem;C_MEM_SEP;GSYM SET_THEORY] THEN ASM_REWRITE_TAC[GSYM st_mem];ALL_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`params:num->V`;
      `k:num`;`ids:num->kexpr list`;`iws:num->num`;`indices:num->V`;`Y:num->V`;`(g:V->num#V list#V)j`]
      SOURCE_MEMBER_OCCURRENCE_READING) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`params:num->V`;
      `w:num`;`k:num`;`ids:num->kexpr list`;`iws:num->num`;`indices:num->V`;`X:num->V`;`Y:num->V`;
      `(g:V->num#V list#V)j`]SOURCE_MEMBER_OCCURRENCE_NOFIT) THEN ASM_REWRITE_TAC[]]);;
let source_recursive_coordinate_support_theorems = [
 "SOURCE_COORDINATE_SUPPORT_SUBSET",SOURCE_COORDINATE_SUPPORT_SUBSET;
 "SOURCE_COORDINATE_SUPPORT_HELD",SOURCE_COORDINATE_SUPPORT_HELD;
 "SOURCE_COORDINATE_SUPPORT_TRANSFER",SOURCE_COORDINATE_SUPPORT_TRANSFER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE COORDINATE SUPPORT VERIFIED] %s\n%!" name)source_recursive_coordinate_support_theorems;;
