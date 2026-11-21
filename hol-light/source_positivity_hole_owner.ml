(* The owner search follows the constructed parent occurrences. Its
   recursive edge is strictly decreasing in position; the finite bound
   is proved sufficient and is not an additional checker guard. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_occurrence_lookup;;
let SOURCE_POS_OWNER_PARENT = new_definition
 `source_posOwnerParent rows b=if b=0 then 0 else source_posParent rows b`;;
let SOURCE_POS_OWNER_FUEL = new_recursive_definition num_RECURSION
 `(!rows b i. source_posOwnerFuel 0 rows b i=0) /\
  (!fuel rows b i. source_posOwnerFuel(SUC fuel)rows b i=
    if i<LENGTH(source_posAnc(source_posIndexedNode rows(source_posOwnerParent rows b))) /\ source_posOwnerParent rows b<b
    then source_posOwnerFuel fuel rows(source_posOwnerParent rows b)i else source_posOwnerParent rows b)`;;
let SOURCE_POS_OWNER = new_definition
 `source_posOwner rows b i=source_posOwnerFuel(SUC b)rows b i`;;
let SOURCE_POS_OWNER_FUEL_STABLE = prove
 (`!b n m rows i. b<n /\ b<m ==> source_posOwnerFuel n rows b i=source_posOwnerFuel m rows b i`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `b:num` THEN DISCH_THEN(LABEL_TAC "owner_induction") THEN
  MAP_EVERY X_GEN_TAC[`n:num`;`m:num`;`rows:(source_pos_tree#num#num)list`;`i:num`] THEN
  MP_TAC(SPEC `n:num`num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n0:num` SUBST_ALL_TAC)) THENL
   [REWRITE_TAC[LT];ALL_TAC] THEN
  MP_TAC(SPEC `m:num`num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `m0:num` SUBST_ALL_TAC)) THENL
   [REWRITE_TAC[LT];ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_OWNER_FUEL] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "owner_induction"(MP_TAC o SPEC `source_posOwnerParent rows b`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL[`n0:num`;`m0:num`;`rows:(source_pos_tree#num#num)list`;`i:num`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LT_SUC_LE;LTE_TRANS];REWRITE_TAC[]]);;
let SOURCE_POS_OWNER_STEP = prove
 (`!rows b i. source_posOwner rows b i=
    if i<LENGTH(source_posAnc(source_posIndexedNode rows(source_posOwnerParent rows b))) /\ source_posOwnerParent rows b<b
    then source_posOwner rows(source_posOwnerParent rows b)i else source_posOwnerParent rows b`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV[SOURCE_POS_OWNER] THEN
  GEN_REWRITE_TAC LAND_CONV[SOURCE_POS_OWNER_FUEL] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_POS_OWNER] THEN MATCH_MP_TAC SOURCE_POS_OWNER_FUEL_STABLE THEN
  ASM_REWRITE_TAC[LT] THEN ASM_MESON_TAC[]);;
let SOURCE_POS_OWNER_ZERO = prove
 (`!rows i. source_posOwner rows 0 i=0`,
  REWRITE_TAC[SOURCE_POS_OWNER;SOURCE_POS_OWNER_FUEL;SOURCE_POS_OWNER_PARENT;LT]);;
let SOURCE_POS_OWNER_BOUND = prove
 (`!b rows i. (!j. j<=b ==> source_posOwnerParent rows j<=j) ==> source_posOwner rows b i<=b`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `b:num` THEN DISCH_THEN(LABEL_TAC "bound_induction") THEN
  MAP_EVERY X_GEN_TAC[`rows:(source_pos_tree#num#num)list`;`i:num`] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[SOURCE_POS_OWNER_STEP] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `source_posOwnerParent rows b` THEN CONJ_TAC THENL
     [REMOVE_THEN "bound_induction"(MP_TAC o SPEC `source_posOwnerParent rows b`) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL[`rows:(source_pos_tree#num#num)list`;`i:num`]) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[LE_TRANS;LT_IMP_LE];REWRITE_TAC[]];ASM_MESON_TAC[LT_IMP_LE]];
    ASM_MESON_TAC[LE_REFL]]);;
let source_positivity_hole_owner_theorems=[
 "SOURCE_POS_OWNER_FUEL_STABLE",SOURCE_POS_OWNER_FUEL_STABLE;
 "SOURCE_POS_OWNER_STEP",SOURCE_POS_OWNER_STEP;
 "SOURCE_POS_OWNER_ZERO",SOURCE_POS_OWNER_ZERO;
 "SOURCE_POS_OWNER_BOUND",SOURCE_POS_OWNER_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY HOLE OWNER VERIFIED] %s\n%!" name)source_positivity_hole_owner_theorems;;
