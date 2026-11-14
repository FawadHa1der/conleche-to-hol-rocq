(* Whole dependent telescope accessibility with a uniform, candidate-
   independent bound.  The ordinary-slot law is an explicit intermediate
   invariant; later source positivity proofs must construct it from U4. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_universe;;
open Set_theory_family;;
open Set_model_ops;;
open Source_hole_spines;;
open Source_recursive_fields;;
open Source_recursive_bounds;;
open Source_recursive_telescope_bounds;;
open Source_recursive_support_sum;;
let SOURCE_TELESCOPE_BOUND_CONS_SUPPORT = prove
 (`!S cval env phi w k ord af f fs l rho a b0 b1. SetTheory S /\
   (!n s s'. source_telescopeAgree k ord n s s' ==> af n s=af n s') /\
   source_ordinaryReadings S cval env phi k ord l(CONS f fs) /\
   source_smallAt S w(af l rho) /\ source_smallAt S w(interp S cval env f phi rho) /\
   st_mem S a(interp S cval env f phi rho) /\ c_subset(st_core S)b0(af l rho) /\
   c_subset(st_core S)b1(source_telescopeBound S cval env phi w ord af fs(SUC l)(vpush a rho)) ==>
   c_subset(st_core S)(source_supportSum S b0 b1)(source_telescopeBound S cval env phi w ord af(CONS f fs)l rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_TELESCOPE_BOUND] THEN
  MATCH_MP_TAC SOURCE_SUPPORT_SUM_SUBSET THEN ASM_SIMP_TAC[SOURCE_GUARD_BOUND_EQ] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[c_subset;GSYM st_mem] THEN X_GEN_TAC `j:V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[st_mem;C_MEM_UNION;GSYM SET_THEORY] THEN
    EXISTS_TAC `source_telescopeBound S cval env phi w ord af fs(SUC l)(vpush a rho)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[C_MEM_IMAGE;GSYM SET_THEORY] THEN EXISTS_TAC `a:V` THEN ASM_REWRITE_TAC[GSYM st_mem];
      ASM_MESON_TAC[c_subset;st_mem]];
    SUBGOAL_THEN `source_telescopeBound S cval env phi w ord af fs(SUC l)(vpush(st_empty S)rho)=
      source_telescopeBound S cval env phi w ord af fs(SUC l)(vpush a rho)` SUBST1_TAC THENL
     [MATCH_MP_TAC SOURCE_TELESCOPE_BOUND_AGREE THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_ORDINARY_READINGS_TAIL];
       MATCH_MP_TAC SOURCE_TELESCOPE_AGREE_PUSH_RECURSIVE THEN ASM_REWRITE_TAC[SOURCE_TELESCOPE_AGREE_REFL]];
      ASM_REWRITE_TAC[]]]);;
let SOURCE_TELE_ACC = new_recursive_definition list_RECURSION
 `(!S cval env phi w af l q r. source_teleAcc S cval env phi w af l q r [] <=> T) /\
  (!S cval env phi w af l q r f fs. source_teleAcc S cval env phi w af l q r(CONS f fs) <=>
    source_fieldAcc S cval env phi w q r(af l)f /\ source_fieldSize S w r(af l) /\
    (!rho rho0. r rho rho0 ==> source_smallAt S w(interp S cval env f phi rho)) /\
    source_teleAcc S cval env phi w af(SUC l)(source_shiftOcc q)(source_underBoth S cval env phi r f)fs)`;;
let SOURCE_TELESCOPE_SUPPORT = prove
 (`!fs S cval env phi w k ord af l q r rho xs. SetTheory S /\
   (!n s s'. source_telescopeAgree k ord n s s' ==> af n s=af n s') /\
   source_ordinaryReadings S cval env phi k ord l fs /\ source_teleAcc S cval env phi w af l q r fs /\
   r rho rho /\ source_spineFit S cval env phi rho fs xs ==>
   ?b g:V->num#V list#V. c_subset(st_core S)b(source_telescopeBound S cval env phi w ord af fs l rho) /\
    (!j. st_mem S j b ==> source_occAdm q(g j) /\ source_occHolds S rho(g j)) /\
    !rho'. r rho rho' /\ (!j. st_mem S j b ==> source_occHolds S rho'(g j)) ==>
      source_spineFit S cval env phi rho' fs xs`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPINE_FIT;SOURCE_TELESCOPE_BOUND] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC[`st_empty S`;`\j:V. (0,([]:V list),st_empty S)`] THEN
    ASM_SIMP_TAC[c_subset;GSYM st_mem;ST_NOT_MEM_EMPTY];
    POP_ASSUM(LABEL_TAC "tail_support") THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_TELE_ACC] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `xs:V list`(cases "list")) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `a0:V`(X_CHOOSE_THEN `a1:V list` SUBST_ALL_TAC))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_SPINE_FIT_CONS;SOURCE_SPINE_FIT]) THEN TRY(FIRST_ASSUM CONTR_TAC) THEN ASM_REWRITE_TAC[SOURCE_SPINE_FIT_CONS] THEN SUBGOAL_THEN `st_mem S a0(interp S cval env h phi rho) /\
      source_spineFit S cval env phi(vpush a0 rho)t a1` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `source_smallAt S w a0` ASSUME_TAC THENL
     [REWRITE_TAC[SOURCE_SMALL_AT] THEN DISCH_TAC THEN REWRITE_TAC[st_mem] THEN
      MATCH_MP_TAC (ISPECL[`st_core S:V set_core`;`st_tg S w`;`interp S cval env h phi rho`;`a0:V`] C_TG_TRANS) THEN
      ASM_SIMP_TAC[GSYM st_mem;st_tg;C_TG_POS;GSYM SET_THEORY] THEN ASM_MESON_TAC[SOURCE_SMALL_AT;st_tg];ALL_TAC] THEN
    UNDISCH_TAC `source_fieldAcc S cval env phi w q r((af:num->(num->V)->V)l)h` THEN REWRITE_TAC[SOURCE_FIELD_ACC] THEN
    DISCH_THEN(MP_TAC o SPECL[`rho:num->V`;`rho:num->V`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `a0:V`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b0:V`(X_CHOOSE_THEN `g0:V->num#V list#V`
      (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "head_transfer"))))) THEN
    SUBGOAL_THEN `source_underBoth S cval env phi r h(vpush a0 rho)(vpush a0 rho)` ASSUME_TAC THENL
     [REWRITE_TAC[SOURCE_UNDER_BOTH] THEN MAP_EVERY EXISTS_TAC[`a0:V`;`rho:num->V`;`rho:num->V`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    USE_THEN "tail_support" (MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `w:num`;`k:num`;`ord:num->bool`;`af:num->(num->V)->V`;`SUC l`;`source_shiftOcc q`;
      `source_underBoth S cval env phi r h`;`vpush a0 rho`;`a1:V list`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_ORDINARY_READINGS_TAIL];ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b1:V`(X_CHOOSE_THEN `g1:V->num#V list#V`
      (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "tail_transfer"))))) THEN
    MP_TAC(ISPECL[`S:st_ops`;`q:num->num->bool`;`rho:num->V`;`a0:V`;`b0:V`;`b1:V`;
      `g0:V->num#V list#V`;`g1:V->num#V list#V`] SOURCE_OCC_SUM_SUPPORT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "sum_transfer")) THEN
    MAP_EVERY EXISTS_TAC[`source_supportSum S b0 b1`;`source_supportDecoder S g0 g1`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_TELESCOPE_BOUND_CONS_SUPPORT THEN MAP_EVERY EXISTS_TAC[`k:num`;`a0:V`] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FIELD_SIZE];
      X_GEN_TAC `rho':num->V` THEN STRIP_TAC THEN
      USE_THEN "sum_transfer" (fun th->STRIP_ASSUME_TAC(MATCH_MP(SPEC `rho':num->V` th)
        (ASSUME `!j. st_mem S j(source_supportSum S b0 b1) ==> source_occHolds S rho'(source_supportDecoder S g0 g1 j)`))) THEN
      SUBGOAL_THEN `st_mem S a0(interp S cval env h phi rho')` ASSUME_TAC THENL
       [USE_THEN "head_transfer" (MATCH_MP_TAC o SPEC `rho':num->V`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
      ASM_REWRITE_TAC[SOURCE_SPINE_FIT_CONS] THEN
      USE_THEN "tail_transfer" (MATCH_MP_TAC o SPEC `vpush a0 rho'`) THEN
      ASM_REWRITE_TAC[SOURCE_UNDER_BOTH] THEN
      MAP_EVERY EXISTS_TAC[`a0:V`;`rho:num->V`;`rho':num->V`] THEN ASM_REWRITE_TAC[]]]);;
let source_recursive_telescope_access_theorems = [
 "SOURCE_TELESCOPE_BOUND_CONS_SUPPORT",SOURCE_TELESCOPE_BOUND_CONS_SUPPORT;
 "SOURCE_TELESCOPE_SUPPORT",SOURCE_TELESCOPE_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE TELESCOPE ACCESS VERIFIED] %s\n%!" name)source_recursive_telescope_access_theorems;;
