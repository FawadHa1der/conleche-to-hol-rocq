(* Exact result substitution semantics under the original field values.
   All parameter expressions are evaluated before their values are pushed. *)
open Con_leche;;
open Source_result_parameter_syntax;;
open Source_field_parameter_values;;
open Graded_context;;
let SOURCE_SHIFT_PARAMETER_FIELDS = prove
 (`!parameters fields rho. shiftE(LENGTH(parameters:V list)+LENGTH(fields:V list))0
    (source_consValues fields(source_consValues parameters rho))=rho`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL[`APPEND(parameters:V list)fields`;`rho:num->V`]SOURCE_SHIFT_CONS_VALUES) THEN
  REWRITE_TAC[LENGTH_APPEND;SOURCE_CONS_VALUES_APPEND]);;
let SOURCE_INSERT_PARAMETER_FIELDS = prove
 (`!parameters fields x rho. instE x(LENGTH(parameters:V list)+LENGTH(fields:V list))
    (source_consValues fields(source_consValues parameters rho))=
    source_consValues fields(source_consValues parameters(vpush x rho))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL[`APPEND(parameters:V list)fields`;`x:V`;`0`;`rho:num->V`]SOURCE_INST_CONS_VALUES) THEN
  REWRITE_TAC[ADD_CLAUSES;LENGTH_APPEND;SOURCE_CONS_VALUES_APPEND;INSTE_ZERO_FUN]);;
let SOURCE_SPECIALIZED_RESULT_VALUE = prove
 (`!args e d S cval env phi rho xs.
   source_fvarRange e<=d /\ source_bvarBound e<=LENGTH args+LENGTH xs /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args ==>
   interp S cval env(source_closeN d(LENGTH xs)(source_specializeResult args(LENGTH xs)e))phi(source_consValues xs rho)=
   interp S cval env(source_closeN d(LENGTH args+LENGTH xs)e)phi
    (source_consValues xs(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)rho))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_SPECIALIZE_RESULT;LENGTH;ADD_CLAUSES;MAP;SOURCE_CONS_VALUES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;LENGTH;ADD_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(source_inst1 h(LENGTH(t:kexpr list)+LENGTH(xs:V list))e)<=d /\
    source_bvarBound(source_inst1 h(LENGTH(t:kexpr list)+LENGTH(xs:V list))e)<=LENGTH t+LENGTH xs` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_RANGE_INSTANTIATE_BOUND THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_BOUND_INSTANTIATE THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1 h(LENGTH(t:kexpr list)+LENGTH(xs:V list))e`;`d:num`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_SPECIALIZE_RESULT;MAP;SOURCE_CONS_VALUES;LENGTH;ADD_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`e:kexpr`;`h:kexpr`;`d:num`;`LENGTH(t:kexpr list)+LENGTH(xs:V list)`]SOURCE_CLOSE_INSTANTIATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INTERP_INST;GSYM SOURCE_READ_AT] THEN
  SUBGOAL_THEN `shiftE(LENGTH(t:kexpr list)+LENGTH(xs:V list))0
    (source_consValues xs(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)t)rho))=rho` SUBST1_TAC THENL
   [MP_TAC(SPECL[`MAP(\a. interp S cval env(source_readAt d a)phi rho)(t:kexpr list)`;`xs:V list`;`rho:num->V`]
     SOURCE_SHIFT_PARAMETER_FIELDS) THEN REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `instE(interp S cval env(source_readAt d h)phi rho)(LENGTH(t:kexpr list)+LENGTH(xs:V list))
    (source_consValues xs(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)t)rho))=
    source_consValues xs(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)t)
      (vpush(interp S cval env(source_readAt d h)phi rho)rho))` SUBST1_TAC THENL
   [MP_TAC(SPECL[`MAP(\a. interp S cval env(source_readAt d a)phi rho)(t:kexpr list)`;`xs:V list`;
     `interp S cval env(source_readAt d h)phi rho`;`rho:num->V`]SOURCE_INSERT_PARAMETER_FIELDS) THEN
    REWRITE_TAC[LENGTH_MAP];REWRITE_TAC[]]);;
let source_result_parameter_values_theorems=[
 "SOURCE_SHIFT_PARAMETER_FIELDS",SOURCE_SHIFT_PARAMETER_FIELDS;
 "SOURCE_INSERT_PARAMETER_FIELDS",SOURCE_INSERT_PARAMETER_FIELDS;
 "SOURCE_SPECIALIZED_RESULT_VALUE",SOURCE_SPECIALIZED_RESULT_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESULT PARAMETER VALUES VERIFIED] %s\n%!" name)source_result_parameter_values_theorems;;
