(* Each source binding carries its exact index and a scoped annotation
   referring only to bindings already available in the source list. *)
open Con_leche;;
open Source_syntax;;
open Source_block_telescope;;
open Source_variable_context;;
open Source_known_variables;;
let SOURCE_BOUND_VARIABLES = new_definition
 `source_boundVariables vars <=> !i x. source_nthOption vars i=SOME x ==>
   ?ty. x=EFVar i ty /\ source_frame i ty /\ source_knownVariables vars ty`;;
let SOURCE_NTH_APPEND_SINGLE = prove
 (`!xs:A list. !h i x. source_nthOption(APPEND xs[h])i=SOME x ==>
   (i<LENGTH xs /\ source_nthOption xs i=SOME x) \/ (i=LENGTH xs /\ x=h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NTH_OPTION_RUN;LENGTH_APPEND;LENGTH;ADD_CLAUSES] THEN
  STRIP_TAC THEN ASM_CASES_TAC `i<LENGTH(xs:A list)` THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN UNDISCH_TAC `EL i(APPEND(xs:A list)[h])=x` THEN ASM_REWRITE_TAC[EL_APPEND];
    SUBGOAL_THEN `i=LENGTH(xs:A list)` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[LT_SUC_LE;NOT_LT;LE_ANTISYM];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `EL(LENGTH(xs:A list))(APPEND xs[h])=x` THEN
    REWRITE_TAC[EL_APPEND;LT_REFL;SUB_REFL;EL;HD] THEN MESON_TAC[]]);;
let SOURCE_KNOWN_APPEND_VARIABLE = prove
 (`!vars ty. source_knownVariables vars ty ==>
   source_knownVariables(APPEND vars[EFVar(LENGTH vars)ty])(EFVar(LENGTH vars)ty)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_KNOWN_FVAR THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_NTH_OPTION_RUN;LENGTH_APPEND;LENGTH;ADD_CLAUSES;LT;EL_APPEND;LT_REFL;SUB_REFL;EL;HD];
    MATCH_MP_TAC SOURCE_KNOWN_APPEND THEN ASM_REWRITE_TAC[]]);;
let SOURCE_BOUND_VARIABLES_SNOC = prove
 (`!vars ty. source_boundVariables vars /\ source_frame(LENGTH vars)ty /\ source_knownVariables vars ty ==>
   source_boundVariables(APPEND vars[EFVar(LENGTH vars)ty])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_BOUND_VARIABLES] THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`x:kexpr`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`vars:kexpr list`;`EFVar(LENGTH(vars:kexpr list))ty`;`i:num`;`x:kexpr`] SOURCE_NTH_APPEND_SINGLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN `?t. x=EFVar i t /\ source_frame i t /\ source_knownVariables vars t`
      (X_CHOOSE_THEN `t:kexpr` STRIP_ASSUME_TAC) THENL [ASM_MESON_TAC[SOURCE_BOUND_VARIABLES];ALL_TAC] THEN
    EXISTS_TAC `t:kexpr` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_KNOWN_APPEND THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `ty:kexpr` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_KNOWN_APPEND THEN ASM_REWRITE_TAC[]]);;
let SOURCE_BOUND_VARIABLES_SELF = prove
 (`!vars x. source_boundVariables vars /\ MEM x vars ==> source_knownVariables vars x`,
  REWRITE_TAC[SOURCE_BOUND_VARIABLES;MEM_EXISTS_EL] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `source_nthOption(vars:kexpr list)i=SOME x` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `?ty. x=EFVar i ty /\ source_frame i ty /\ source_knownVariables vars ty`
    (X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_KNOWN_FVAR]);;
let source_bound_variables_theorems = [
 "SOURCE_NTH_APPEND_SINGLE",SOURCE_NTH_APPEND_SINGLE;
 "SOURCE_KNOWN_APPEND_VARIABLE",SOURCE_KNOWN_APPEND_VARIABLE;
 "SOURCE_BOUND_VARIABLES_SNOC",SOURCE_BOUND_VARIABLES_SNOC;
 "SOURCE_BOUND_VARIABLES_SELF",SOURCE_BOUND_VARIABLES_SELF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BOUND VARIABLES VERIFIED] %s\n%!" name)source_bound_variables_theorems;;
