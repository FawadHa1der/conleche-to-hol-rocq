(* Decode the disjoint union of one field's occurrences and the remaining
   telescope's occurrences.  The pushed field is not a recursive hole:
   shifted admission forces every tail occurrence past that binder. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_types;;
open Set_theory_sigma;;
open Set_model_ops;;
open Source_recursive_fields;;
open Source_recursive_bounds;;
let SOURCE_SUPPORT_DECODER = new_definition
 `source_supportDecoder S (g0:V->num#V list#V) g1 p =
   if c_sfst(st_core S)p=st_empty S then g0(c_ssnd(st_core S)p)
   else source_occDown(g1(c_ssnd(st_core S)p))`;;
let SOURCE_SUPPORT_DECODER_LEFT = prove
 (`!S g0 g1 b. SetTheory S ==>
   source_supportDecoder S g0 g1(c_kpair(st_core S)(st_empty S)b)=g0 b`,
  SIMP_TAC[SOURCE_SUPPORT_DECODER;C_SFST_KPAIR;C_SSND_KPAIR;GSYM SET_THEORY]);;
let SOURCE_SUPPORT_DECODER_RIGHT = prove
 (`!S g0 g1 b. SetTheory S ==>
   source_supportDecoder S g0 g1(c_kpair(st_core S)(c_unit(st_core S))b)=source_occDown(g1 b)`,
  SIMP_TAC[SOURCE_SUPPORT_DECODER;C_SFST_KPAIR;C_SSND_KPAIR;ST_EMPTY_CORE;C_UNIT_NE_EMPTY;GSYM SET_THEORY]);;
let SOURCE_OCC_SUM_SUPPORT = prove
 (`!S q rho a b0 b1 g0 g1. SetTheory S /\
   (!j. st_mem S j b0 ==> source_occAdm q(g0 j) /\ source_occHolds S rho(g0 j)) /\
   (!j. st_mem S j b1 ==> source_occAdm(source_shiftOcc q)(g1 j) /\ source_occHolds S(vpush a rho)(g1 j)) ==>
   (!p. st_mem S p(source_supportSum S b0 b1) ==>
     source_occAdm q(source_supportDecoder S g0 g1 p) /\ source_occHolds S rho(source_supportDecoder S g0 g1 p)) /\
   (!rho'. (!p. st_mem S p(source_supportSum S b0 b1) ==> source_occHolds S rho'(source_supportDecoder S g0 g1 p)) ==>
    (!j. st_mem S j b0 ==> source_occHolds S rho'(g0 j)) /\
    (!j. st_mem S j b1 ==> source_occHolds S(vpush a rho')(g1 j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `p:V` THEN ASM_SIMP_TAC[SOURCE_SUPPORT_SUM_MEM] THEN
    DISCH_THEN(DISJ_CASES_THEN(X_CHOOSE_THEN `j:V` STRIP_ASSUME_TAC)) THENL
     [ASM_SIMP_TAC[SOURCE_SUPPORT_DECODER_LEFT];
      ASM_SIMP_TAC[SOURCE_SUPPORT_DECODER_RIGHT] THEN SUBGOAL_THEN `source_occAdm(source_shiftOcc q)((g1:V->num#V list#V)j) /\
        source_occHolds S(vpush a rho)(g1 j)` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
      MP_TAC(ISPECL[`q:num->num->bool`;`(g1:V->num#V list#V)j`] SOURCE_OCC_SHIFT_DOWN) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL[`S:st_ops`;`rho:num->V`;`a:V`;`(g1:V->num#V list#V)j`] SOURCE_OCC_PUSH_DOWN) THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `rho':num->V` THEN DISCH_TAC THEN CONJ_TAC THEN
    X_GEN_TAC `j:V` THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `c_kpair(st_core S)(st_empty S)j`) THEN
      ASM_SIMP_TAC[SOURCE_SUPPORT_SUM_LEFT;SOURCE_SUPPORT_DECODER_LEFT];
      SUBGOAL_THEN `~(FST((g1:V->num#V list#V)j)=0)` ASSUME_TAC THENL
       [ASM_MESON_TAC[SOURCE_OCC_SHIFT_DOWN];ALL_TAC] THEN
      ASM_SIMP_TAC[SOURCE_OCC_PUSH_DOWN] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `c_kpair(st_core S)(c_unit(st_core S))j`) THEN
      ASM_SIMP_TAC[SOURCE_SUPPORT_SUM_RIGHT;SOURCE_SUPPORT_DECODER_RIGHT]]]);;
let source_recursive_support_sum_theorems = [
 "SOURCE_SUPPORT_DECODER_LEFT",SOURCE_SUPPORT_DECODER_LEFT;
 "SOURCE_SUPPORT_DECODER_RIGHT",SOURCE_SUPPORT_DECODER_RIGHT;
 "SOURCE_OCC_SUM_SUPPORT",SOURCE_OCC_SUM_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE SUPPORT SUM VERIFIED] %s\n%!" name)source_recursive_support_sum_theorems;;
