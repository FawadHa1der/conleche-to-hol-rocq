(* Graded spines with a non-proof result turn weak source argument
   comparisons into exact values at their shared dependent domains. *)
open Con_leche;;
open Spine_model;;
open Source_spine_weak_equal;;
open Source_comparison_values;;
let SOURCE_SPINE_SLOTS_WEAK_EQUAL = prove
 (`!xs S f ys. SetTheory S /\ spine_slots S f xs /\ spine_slots S f ys /\
   ~(spine_apps S f xs=st_pt S) /\ ALL2(source_weakEq S)xs ys ==> xs=ys`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:V list`(cases "list")) THEN REWRITE_TAC[ALL2];ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `y:V`(X_CHOOSE_THEN `zs:V list` SUBST_ALL_TAC))
    (ISPEC `ys:V list` list_CASES) THEN REWRITE_TAC[ALL2;spine_apps] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[spine_slots](ASSUME `spine_slots S f(CONS h t)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2(X_CHOOSE_THEN `p:bool`(X_CHOOSE_THEN `A:V`(X_CHOOSE_THEN `B:V->V` STRIP_ASSUME_TAC)))ASSUME_TAC) THEN
  MP_TAC(REWRITE_RULE[spine_slots](ASSUME `spine_slots S f(CONS y zs)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2(X_CHOOSE_THEN `q:bool`(X_CHOOSE_THEN `C:V`(X_CHOOSE_THEN `D:V->V` STRIP_ASSUME_TAC)))ASSUME_TAC) THEN
  SUBGOAL_THEN `~(f=st_pt S)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(spine_apps S(st_app S f h)t=st_pt S)` THEN
    ASM_REWRITE_TAC[SPINE_APP_PT;SPINE_APPS_PT];ALL_TAC] THEN
  SUBGOAL_THEN `~(p:bool) /\ ~(q:bool)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `st_mem S f(st_piR S p A B)`;
      UNDISCH_TAC `st_mem S f(st_piR S q C D)`] THEN
    ASM_SIMP_TAC[st_piR;ST_ITEV_TRUE;ST_MEM_TRUTHVAL];ALL_TAC] THEN
  SUBGOAL_THEN `A:V=C` ASSUME_TAC THENL
   [ACCEPT_TAC(MATCH_MP(SPECL[`S:st_ops`;`A:V`;`B:V->V`;`C:V`;`D:V->V`;`f:V`]SPINE_PISET_DOMAIN)
      (CONJ(ASSUME `SetTheory S`)
       (CONJ(SIMP_RULE[ASSUME `SetTheory S`;st_piR;ASSUME `~(p:bool)`;ST_ITEV_FALSE](ASSUME `st_mem S f(st_piR S p A B)`))
        (SIMP_RULE[ASSUME `SetTheory S`;st_piR;ASSUME `~(q:bool)`;ST_ITEV_FALSE](ASSUME `st_mem S f(st_piR S q C D)`)))));ALL_TAC] THEN
  SUBGOAL_THEN `h:V=y` SUBST_ALL_TAC THENL
   [ACCEPT_TAC(MATCH_MP(SPECL[`S:st_ops`;`A:V`;`h:V`;`y:V`]SOURCE_WEAK_SAME_TYPE_EQ)
      (CONJ(ASSUME `SetTheory S`)
       (CONJ(MATCH_MP(ASSUME `~(p:bool) ==> st_IsTy S A`)(ASSUME `~(p:bool)`))
        (CONJ(ASSUME `st_mem S h A`)
         (CONJ(REWRITE_RULE[GSYM(ASSUME `A:V=C`)](ASSUME `st_mem S y C`))
          (ASSUME `source_weakEq S h y`))))));
    REWRITE_TAC[CONS_11] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC[`S:st_ops`;`st_app S f y`] THEN ASM_REWRITE_TAC[]]);;
let source_spine_slots_weak_equal_theorems=[
 "SOURCE_SPINE_SLOTS_WEAK_EQUAL",SOURCE_SPINE_SLOTS_WEAK_EQUAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SPINE SLOTS WEAK EQUAL VERIFIED] %s\n%!" name)source_spine_slots_weak_equal_theorems;;
