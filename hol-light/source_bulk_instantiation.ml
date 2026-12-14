(* The missing bulk/chained substitution algebra. The replacement-list
   induction is genuine: a bvar can recurse into an earlier replacement,
   so ordinary expression induction alone is insufficient. *)
open Con_leche;;
open Source_syntax;;
open Source_list_inst;;
let source_bulk_instantiation_constructor_tac =
  REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_FVAR;SOURCE_INSTANTIATE_LIST_SORT;
   SOURCE_INSTANTIATE_LIST_CONST;SOURCE_INSTANTIATE_LIST_APP;SOURCE_INSTANTIATE_LIST_LAM;
   SOURCE_INSTANTIATE_LIST_PI;SOURCE_INSTANTIATE_LIST_LET;SOURCE_INSTANTIATE_LIST_LIT;
   SOURCE_INSTANTIATE_LIST_PROJ;SOURCE_INST1];;
let SOURCE_INSTANTIATE_LIST_CONS_BOUND = prove
 (`!bound vs. LENGTH vs<bound ==> !e v d.
   source_instantiateList(CONS v vs)e d=
   source_inst1 v d(source_instantiateList vs e(SUC d))`,
  INDUCT_TAC THENL [REWRITE_TAC[LT];ALL_TAC] THEN
  X_GEN_TAC `vs:kexpr list` THEN DISCH_TAC THEN
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THENL
   [ALL_TAC;
    source_bulk_instantiation_constructor_tac;
    source_bulk_instantiation_constructor_tac;
    source_bulk_instantiation_constructor_tac;
    source_bulk_instantiation_constructor_tac;
    source_bulk_instantiation_constructor_tac;
    source_bulk_instantiation_constructor_tac;
    source_bulk_instantiation_constructor_tac;
    source_bulk_instantiation_constructor_tac;
    source_bulk_instantiation_constructor_tac] THEN
  MAP_EVERY X_GEN_TAC [`i:num`;`v:kexpr`;`d:num`] THEN
  ASM_CASES_TAC `i:num<d` THENL
   [ASM_SIMP_TAC[SOURCE_INSTANTIATE_LIST_BVAR;SOURCE_INST1;
     ARITH_RULE `i<d ==> i<SUC d /\ ~(i=d) /\ ~(d<i)`];ALL_TAC] THEN
  ASM_CASES_TAC `i:num=d` THENL
   [ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_BVAR;SOURCE_INST1;SUB_REFL;LENGTH;
     LT_0;SOURCE_TAKE_ZERO;SOURCE_NTH;SOURCE_INSTANTIATE_LIST_NIL;
     ARITH_RULE `d<SUC d`;LT_REFL];ALL_TAC] THEN
  SUBGOAL_THEN `?j. i=SUC d+j` (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `i-SUC d:num` THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_CASES_TAC `j<LENGTH(vs:kexpr list)` THENL
   [ASM_SIMP_TAC[SOURCE_INSTANTIATE_LIST_BVAR;LENGTH;LT_SUC;SOURCE_TAKE;SOURCE_NTH;
      NOT_SUC;SUC_SUB1;ARITH_RULE `~(SUC d+j<d)`;
      ARITH_RULE `~(SUC d+j<SUC d)`;ARITH_RULE `(SUC d+j)-d=SUC j`;
      ARITH_RULE `(SUC d+j)-SUC d=j`] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[RIGHT_IMP_FORALL_THM]) THEN
    ASM_MESON_TAC[SOURCE_TAKE_LE;LTE_TRANS;LT_SUC_LE;LET_TRANS];
    ASM_SIMP_TAC[SOURCE_INSTANTIATE_LIST_BVAR;LENGTH;LT_SUC;
      ARITH_RULE `~(SUC d+j<d)`;ARITH_RULE `~(SUC d+j<SUC d)`;
      ARITH_RULE `(SUC d+j)-d=SUC j`;ARITH_RULE `(SUC d+j)-SUC d=j`] THEN
    SUBGOAL_THEN `d<(SUC d+j)-LENGTH(vs:kexpr list)` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_INST1;ARITH_RULE `d<x ==> ~(x=d)`] THEN
    AP_TERM_TAC THEN ARITH_TAC]);;
let SOURCE_INSTANTIATE_LIST_CONS = prove
 (`!vs e v d. source_instantiateList(CONS v vs)e d=
   source_inst1 v d(source_instantiateList vs e(SUC d))`,
  MESON_TAC[SOURCE_INSTANTIATE_LIST_CONS_BOUND;LT_SUC_REFL]);;
let SOURCE_INSTANTIATE_LIST_SINGLE = prove
 (`!e v d. source_instantiateList[v]e d=source_inst1 v d e`,
  REWRITE_TAC[SOURCE_INSTANTIATE_LIST_CONS;SOURCE_INSTANTIATE_LIST_NIL]);;
let SOURCE_REVERSED_ACCUMULATOR_PUSH = prove
 (`!acc a body d.
   source_instantiateList(REVERSE(APPEND acc[a]))body d=
   source_inst1 a d(source_instantiateList(REVERSE acc)body(SUC d))`,
  REWRITE_TAC[REVERSE_APPEND;REVERSE;APPEND;SOURCE_INSTANTIATE_LIST_CONS]);;
let SOURCE_BULK_PI_STEP = prove
 (`!acc a dom body.
   source_instantiateList(REVERSE acc)(EForall dom body)0=
    EForall(source_instantiateList(REVERSE acc)dom 0)
     (source_instantiateList(REVERSE acc)body 1) /\
   source_inst1 a 0(source_instantiateList(REVERSE acc)body 1)=
    source_instantiateList(REVERSE(APPEND acc[a]))body 0`,
  REWRITE_TAC[SOURCE_INSTANTIATE_LIST_PI;SOURCE_REVERSED_ACCUMULATOR_PUSH;ONE]);;
let source_bulk_instantiation_theorems=[
 "SOURCE_INSTANTIATE_LIST_CONS_BOUND",SOURCE_INSTANTIATE_LIST_CONS_BOUND;
 "SOURCE_INSTANTIATE_LIST_CONS",SOURCE_INSTANTIATE_LIST_CONS;
 "SOURCE_INSTANTIATE_LIST_SINGLE",SOURCE_INSTANTIATE_LIST_SINGLE;
 "SOURCE_REVERSED_ACCUMULATOR_PUSH",SOURCE_REVERSED_ACCUMULATOR_PUSH;
 "SOURCE_BULK_PI_STEP",SOURCE_BULK_PI_STEP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BULK INSTANTIATION VERIFIED] %s\n%!" name)source_bulk_instantiation_theorems;;
