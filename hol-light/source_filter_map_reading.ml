(* Successful filtering preserves the order of semantic outputs when its
   individual optional results agree with the source classification. *)
open Con_leche;;
open Source_class_generate;;
let SOURCE_FILTER_MAP_READING = prove
 (`!xs:A list. !f:A->(B option)option. !ys read:B->C. !classify:A->D option. !value:D->C.
   source_optionFilterMapM f xs=SOME ys /\
   (!x q. MEM x xs /\ f x=SOME q ==> source_optionMap read q=source_optionMap value(classify x)) ==>
   MAP read ys=MAP value(source_filterMap classify xs)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPTION_FILTER_MAP_M;injectivity "option"] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (K ALL_TAC)) THEN REWRITE_TAC[SOURCE_FILTER_MAP;MAP];
    POP_ASSUM(LABEL_TAC "IH")] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPTION_FILTER_MAP_M;SOURCE_OPTION_BIND_SOME;injectivity "option"] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `q:B option`(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `zs:B list` STRIP_ASSUME_TAC)))
    (LABEL_TAC "reading")) THEN
  SUBGOAL_THEN `MAP(read:B->C)zs=MAP(value:D->C)(source_filterMap(classify:A->D option)t)` ASSUME_TAC THENL
   [USE_THEN "IH" MATCH_MP_TAC THEN EXISTS_TAC `f:A->(B option)option` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC[`x:A`;`v:B option`] THEN STRIP_TAC THEN USE_THEN "reading" MATCH_MP_TAC THEN ASM_REWRITE_TAC[MEM];ALL_TAC] THEN
  SUBGOAL_THEN `source_optionMap(read:B->C)q=source_optionMap(value:D->C)((classify:A->D option)h)` (LABEL_TAC "head") THENL
   [USE_THEN "reading" MATCH_MP_TAC THEN ASM_REWRITE_TAC[MEM];ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `a:B` SUBST_ALL_TAC)(ISPEC `q:B option`(cases "option")) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THENL
   [UNDISCH_TAC `(zs:B list)=ys` THEN DISCH_THEN(SUBST_ALL_TAC o SYM);
    UNDISCH_TAC `CONS(a:B)zs=ys` THEN DISCH_THEN(SUBST_ALL_TAC o SYM)] THEN
  REMOVE_THEN "head" MP_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:D` ASSUME_TAC)(ISPEC `(classify:A->D option)h`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_OPTION_MAP;SOURCE_FILTER_MAP;MAP;distinctness "option";injectivity "option";CONS_11]);;
let source_filter_map_reading_theorems=["SOURCE_FILTER_MAP_READING",SOURCE_FILTER_MAP_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FILTER MAP READING VERIFIED] %s\n%!" name)source_filter_map_reading_theorems;;
