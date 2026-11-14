(* Split the rule arguments at the actual generated prefix length. Both
   pieces retain their dependent domains and the original value order. *)
open Con_leche;;
open Source_hole_spines;;
open Source_canonical_context;;
let SOURCE_SPINE_FIT_APPEND = prove
 (`!fs S cval env phi rho rest prefix xs. LENGTH(prefix:V list)=LENGTH fs ==>
   (source_spineFit S cval env phi rho(APPEND fs rest)(APPEND prefix xs) <=>
     source_spineFit S cval env phi rho fs prefix /\
     source_spineFit S cval env phi(source_consValues prefix rho)rest xs)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH;LENGTH_EQ_NIL] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[APPEND;SOURCE_SPINE_FIT_NIL;SOURCE_CONS_VALUES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `prefix:V list`(cases "list")) THEN
  REWRITE_TAC[LENGTH;NOT_SUC;SUC_INJ;APPEND;SOURCE_SPINE_FIT_CONS;SOURCE_CONS_VALUES] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[] THEN MESON_TAC[]);;
let SOURCE_RULE_PREFIX_FIT = prove
 (`!pre fs S cval env phi rho prefix xs. LENGTH(prefix:V list)=LENGTH pre ==>
   (source_spineFit S cval env phi rho(source_readFields 0(APPEND pre fs))(APPEND prefix xs) <=>
     source_spineFit S cval env phi rho(source_readFields 0 pre)prefix /\
     source_spineFit S cval env phi(source_consValues prefix rho)(source_readFields(LENGTH pre)fs)xs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_READ_FIELDS_APPEND;ADD_CLAUSES;SOURCE_SPINE_FIT_APPEND;SOURCE_READ_FIELDS_LENGTH]);;
let source_rule_prefix_fit_theorems=[
 "SOURCE_SPINE_FIT_APPEND",SOURCE_SPINE_FIT_APPEND;
 "SOURCE_RULE_PREFIX_FIT",SOURCE_RULE_PREFIX_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RULE PREFIX FIT VERIFIED] %s\n%!" name)source_rule_prefix_fit_theorems;;
