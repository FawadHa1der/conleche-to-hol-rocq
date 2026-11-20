(* Dependent arguments can be constructed in source order. The obligation
   for a position may use exactly the already fitted preceding values. *)
open Con_leche;;
open Source_read_spine_entries;;
let SOURCE_SPINE_FROM_FITTING_PREFIXES = prove
 (`!fs S cval env phi rho values.
   LENGTH values=LENGTH fs /\
   (!i. i<LENGTH fs /\ source_spineFit S cval env phi rho(source_take i fs)(source_take i values) ==>
    st_mem S(EL i values)(interp S cval env(EL i fs)phi(source_consValues(source_take i values)rho))) ==>
   source_spineFit S cval env phi rho fs values`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPINE_FIT;LENGTH] THEN MESON_TAC[LENGTH_EQ_NIL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `values:V list`(cases "list")) THEN
  REWRITE_TAC[LENGTH;NOT_SUC;SUC_INJ;SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S(a0:V)(interp S cval env(h:kexpr)phi rho)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[LT_0;EL;HD;SOURCE_TAKE_ZERO;SOURCE_CONS_VALUES;SOURCE_SPINE_FIT_NIL];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `SUC i`) THEN
  ASM_REWRITE_TAC[LT_SUC;EL;TL;SOURCE_TAKE;NOT_SUC;SUC_SUB1;SOURCE_CONS_VALUES;SOURCE_SPINE_FIT_CONS]);;
let source_sequential_spine_theorems=["SOURCE_SPINE_FROM_FITTING_PREFIXES",SOURCE_SPINE_FROM_FITTING_PREFIXES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SEQUENTIAL SPINE VERIFIED] %s\n%!" name)source_sequential_spine_theorems;;
