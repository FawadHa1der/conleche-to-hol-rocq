(* The recursor's exact input spine splits into its common prefix, original
   index telescope and final typed major, with no approximation of domains. *)
open Con_leche;;
open Source_recursor_value;;
open Source_rule_prefix_fit;;
let SOURCE_RECURSOR_INPUT_FIT = prove
 (`!g fvs major S cval env phi rho prefix indices v.
   LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\ LENGTH(indices:V list)=LENGTH fvs ==>
   (source_spineFit S cval env phi rho(source_recursorFields g fvs major)(APPEND prefix(APPEND indices[v])) <=>
    source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
    source_spineFit S cval env phi(source_consValues prefix rho)
      (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices /\
    st_mem S v(interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)major)phi
      (source_consValues indices(source_consValues prefix rho))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_RECURSOR_FIELDS;SOURCE_READ_FIELDS_APPEND;SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP;
    ADD_CLAUSES;SOURCE_SPINE_FIT_APPEND;SOURCE_READ_FIELDS;SOURCE_SPINE_FIT_CONS;SOURCE_SPINE_FIT_NIL]);;
let SOURCE_LIST_COUNT_SPLIT = prove
 (`!n xs:A list. n<=LENGTH xs ==> ?prefix rest. xs=APPEND prefix rest /\ LENGTH prefix=n`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `[]:A list` THEN EXISTS_TAC `xs:A list` THEN
    REWRITE_TAC[APPEND;LENGTH];ALL_TAC] THEN
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:A list`(cases "list")) THEN REWRITE_TAC[LENGTH;LE_SUC;LE;NOT_SUC] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a1:A list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `prefix:A list`(X_CHOOSE_THEN `rest:A list` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `CONS(a0:A)prefix` THEN EXISTS_TAC `rest:A list` THEN ASM_REWRITE_TAC[APPEND;LENGTH]);;
let SOURCE_LIST_PREFIX_INDICES_MAJOR = prove
 (`!values:A list. !p i. LENGTH values=p+i+1 ==>
   ?prefix indices v. values=APPEND prefix(APPEND indices[v]) /\ LENGTH prefix=p /\ LENGTH indices=i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`p:num`;`values:A list`]SOURCE_LIST_COUNT_SPLIT) THEN
  ASM_REWRITE_TAC[GSYM ADD_ASSOC;LE_ADD] THEN
  DISCH_THEN(X_CHOOSE_THEN `prefix:A list`(X_CHOOSE_THEN `rest:A list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `LENGTH(rest:A list)=i+1` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `LENGTH:A list->num`(ASSUME `values:A list=APPEND prefix rest`)) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;GSYM ADD_ASSOC;EQ_ADD_LCANCEL] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`i:num`;`rest:A list`]SOURCE_LIST_COUNT_SPLIT) THEN ASM_REWRITE_TAC[LE_ADD] THEN
  DISCH_THEN(X_CHOOSE_THEN `indices:A list`(X_CHOOSE_THEN `last:A list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `LENGTH(last:A list)=1` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `LENGTH:A list->num`(ASSUME `rest:A list=APPEND indices last`)) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;EQ_ADD_LCANCEL] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?v:A. last=[v]` (X_CHOOSE_THEN `v:A` ASSUME_TAC) THENL
   [MP_TAC(ASSUME `LENGTH(last:A list)=1`) THEN REWRITE_TAC[ONE;LENGTH_EQ_CONS;LENGTH_EQ_NIL] THEN MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`prefix:A list`;`indices:A list`;`v:A`] THEN ASM_REWRITE_TAC[]);;
let source_recursor_input_fit_theorems=[
 "SOURCE_RECURSOR_INPUT_FIT",SOURCE_RECURSOR_INPUT_FIT;
 "SOURCE_LIST_COUNT_SPLIT",SOURCE_LIST_COUNT_SPLIT;
 "SOURCE_LIST_PREFIX_INDICES_MAJOR",SOURCE_LIST_PREFIX_INDICES_MAJOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSOR INPUT FIT VERIFIED] %s\n%!" name)source_recursor_input_fit_theorems;;
