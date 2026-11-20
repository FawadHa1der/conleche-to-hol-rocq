(* Build a dependent semantic argument spine from the readings at its
   exact source telescope positions and preceding argument values. *)
open Con_leche;;
open Source_prefix_membership;;
let SOURCE_READ_SPINE_FROM_ENTRIES = prove
 (`!fs d S cval env phi rho values.
   LENGTH values=LENGTH fs /\
   (!i. i<LENGTH fs ==> st_mem S(EL i values)
     (interp S cval env(source_readAt(d+i)(EL i fs))phi(source_consValues(source_take i values)rho))) ==>
   source_spineFit S cval env phi rho(source_readFields d fs)values`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_READ_FIELDS;SOURCE_SPINE_FIT;LENGTH] THEN
    MESON_TAC[LENGTH_EQ_NIL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `v:V`(X_CHOOSE_THEN `rest:V list` SUBST_ALL_TAC))
    (ISPEC `values:V list`(cases "list")) THEN
  REWRITE_TAC[LENGTH;NOT_SUC;SUC_INJ;SOURCE_READ_FIELDS;SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPEC `0`(ASSUME `!i. i<SUC(LENGTH(t:kexpr list)) ==> st_mem S(EL i(CONS(v:V)rest))
      (interp S cval env(source_readAt(d+i)(EL i(CONS(h:kexpr)t)))phi(source_consValues(source_take i(CONS v rest))rho))`)) THEN
    REWRITE_TAC[LT_0;EL;HD;SOURCE_TAKE_ZERO;SOURCE_CONS_VALUES;ADD_CLAUSES];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC i`) THEN
    ASM_REWRITE_TAC[LT_SUC;EL;TL;SOURCE_TAKE;NOT_SUC;SUC_SUB1;SOURCE_CONS_VALUES;ADD_CLAUSES]]);;
let source_read_spine_entries_theorems=[
 "SOURCE_READ_SPINE_FROM_ENTRIES",SOURCE_READ_SPINE_FROM_ENTRIES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE READ SPINE ENTRIES VERIFIED] %s\n%!" name)source_read_spine_entries_theorems;;
