(* Original source parameter variables read the corresponding finite
   prefix under the actual generated binder frame. *)
open Con_leche;;
open Source_bound_variables;;
open Source_generated_arguments;;
open Source_slot_prefix_count;;
open Source_former_parameters;;
open Source_block_telescope;;
open Source_rule_split;;
open Source_rule_scope;;
open Plain_rule;;
open Source_list_inst;;
open Source_graph_recursor_value;;
open Source_shift_bulk;;
let SOURCE_BOUND_PREFIX_VALUES = prove
 (`!vars prefix S cval env phi rho n.
   source_boundVariables vars /\ n<=LENGTH vars /\ LENGTH vars<=LENGTH prefix ==>
   MAP(\e. interp S cval env(source_readAt(LENGTH prefix)e)phi(source_consValues prefix rho))(source_take n vars)=
    source_take n prefix`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `n<=LENGTH(prefix:V list)` ASSUME_TAC THENL [ASM_MESON_TAC[LE_TRANS];ALL_TAC] THEN
  REWRITE_TAC[LIST_EQ;LENGTH_MAP] THEN ASM_SIMP_TAC[SOURCE_TAKE_LENGTH_EQ] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `i<LENGTH(vars:kexpr list) /\ i<LENGTH(prefix:V list)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LTE_TRANS];ALL_TAC] THEN
  ASM_SIMP_TAC[EL_MAP;SOURCE_TAKE_LENGTH_EQ;SOURCE_TAKE_ENTRY] THEN
  MP_TAC(SPECL[`i:num`;`EL i(vars:kexpr list)`](REWRITE_RULE[SOURCE_BOUND_VARIABLES](ASSUME `source_boundVariables vars`))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[SOURCE_READ_VARIABLE_VALUE]);;
let SOURCE_TAKE_NESTED_PREFIX = prove
 (`!n m xs:A list. n<=m ==> source_take n(source_take m xs)=source_take n xs`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_TAKE_ZERO];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `m:num` num_CASES) THEN
  REWRITE_TAC[LE;NOT_SUC;LE_SUC] THEN DISCH_TAC THEN
  STRUCT_CASES_TAC(ISPEC `xs:A list`(cases "list")) THEN
  ASM_SIMP_TAC[SOURCE_TAKE;NOT_SUC;SUC_SUB1]);;
let SOURCE_BOUND_PARAMETER_RUNTIME_VALUES = prove
 (`!vars S oldval oldenv psi base cval env phi rho d args rp.
   source_boundVariables vars /\ LENGTH vars<=rp /\ rp<=LENGTH args ==>
   MAP(\e. interp S oldval oldenv(source_readAt rp e)psi
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take rp args))base))vars=
   MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take(LENGTH vars)args)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`vars:kexpr list`;`MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take rp args)`;
    `S:st_ops`;`oldval:kname->(kname->num)->V`;`oldenv:kenv`;`psi:kname->num`;`base:num->V`;`LENGTH(vars:kexpr list)`]SOURCE_BOUND_PREFIX_VALUES) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LE_REFL;LENGTH_MAP;SOURCE_RULE_TAKE_LENGTH];ALL_TAC] THEN
  ASM_SIMP_TAC[LENGTH_MAP;SOURCE_RULE_TAKE_LENGTH] THEN
  REWRITE_TAC[SOURCE_RULE_TAKE;SOURCE_TAKE_MAP] THEN ASM_SIMP_TAC[SOURCE_TAKE_NESTED_PREFIX] THEN
  MP_TAC(ISPECL[`vars:kexpr list`;`[]:kexpr list`]SOURCE_TAKE_APPEND_PREFIX) THEN REWRITE_TAC[APPEND_NIL] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;
let source_bound_prefix_values_theorems=[
 "SOURCE_BOUND_PREFIX_VALUES",SOURCE_BOUND_PREFIX_VALUES;
 "SOURCE_TAKE_NESTED_PREFIX",SOURCE_TAKE_NESTED_PREFIX;
 "SOURCE_BOUND_PARAMETER_RUNTIME_VALUES",SOURCE_BOUND_PARAMETER_RUNTIME_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BOUND PREFIX VALUES VERIFIED] %s\n%!" name)source_bound_prefix_values_theorems;;
