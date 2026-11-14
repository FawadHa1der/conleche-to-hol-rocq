(* Specializing an entire raw field telescope with actual source parameter
   expressions is equivalent to pushing their interpreted values. *)
open Con_leche;;
open Source_field_instantiation;;
let SOURCE_INST_FIELDS_BOUNDS = prove
 (`!fs v d k. source_rawTelescopeBounds d(SUC k)fs /\ source_fvarRange v<=d /\ source_bvarBound v=0 ==>
   source_rawTelescopeBounds d k(source_instFields v k fs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_RAW_TELESCOPE_BOUNDS;SOURCE_INST_FIELDS] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[SOURCE_RANGE_INSTANTIATE_BOUND;SOURCE_BOUND_INSTANTIATE]);;
let SOURCE_SPECIALIZE_FIELDS = new_recursive_definition list_RECURSION
 `(!fs. source_specializeFields [] fs=fs) /\
  (!a args fs. source_specializeFields(CONS a args)fs=source_specializeFields args(source_instFields a(LENGTH args)fs))`;;
let SOURCE_SPECIALIZE_FIELDS_LENGTH = prove
 (`!args fs. LENGTH(source_specializeFields args fs)=LENGTH fs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_SPECIALIZE_FIELDS;SOURCE_INST_FIELDS_LENGTH]);;
let SOURCE_INST_CONS_VALUES = prove
 (`!xs a k rho. instE a(k+LENGTH xs)(source_consValues xs rho)=source_consValues xs(instE a k rho)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CONS_VALUES;LENGTH;ADD_CLAUSES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL[`a:V`;`SUC k`;`vpush(h:V)(rho:num->V)`]) THEN
  REWRITE_TAC[SOURCE_CONS_VALUES;LENGTH;ADD_CLAUSES;GSYM VPUSH_INSTE_FUN]);;
let SOURCE_SPECIALIZED_FIELDS_FIT = prove
 (`!args fs d S cval env phi rho xs.
   source_rawTelescopeBounds d(LENGTH args)fs /\ ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args ==>
   (source_spineFit S cval env phi rho(source_closedFields d 0(source_specializeFields args fs))xs <=>
    source_spineFit S cval env phi
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)rho)
     (source_closedFields d(LENGTH args)fs)xs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_SPECIALIZE_FIELDS;MAP;SOURCE_CONS_VALUES;LENGTH];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;LENGTH] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_rawTelescopeBounds d(LENGTH(t:kexpr list))(source_instFields h(LENGTH t)fs)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INST_FIELDS_BOUNDS THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_instFields h(LENGTH(t:kexpr list))fs`;`d:num`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_SPECIALIZE_FIELDS;MAP;SOURCE_CONS_VALUES;LENGTH] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`fs:kexpr list`;`h:kexpr`;`d:num`;`LENGTH(t:kexpr list)`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;
   `source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)(t:kexpr list))rho`;`xs:V list`]
   SOURCE_INSTANTIATED_FIELDS_FIT) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `shiftE(LENGTH(t:kexpr list))0
   (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)t)rho)=rho` SUBST1_TAC THENL
   [MP_TAC(SPECL[`MAP(\a. interp S cval env(source_readAt d a)phi rho)(t:kexpr list)`;`rho:num->V`]
     SOURCE_SHIFT_CONS_VALUES) THEN REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `instE(interp S cval env(source_readAt d h)phi rho)(LENGTH(t:kexpr list))
   (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)t)rho)=
   source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)t)
    (vpush(interp S cval env(source_readAt d h)phi rho)rho)` SUBST1_TAC THENL
   [MP_TAC(SPECL[`MAP(\a. interp S cval env(source_readAt d a)phi rho)(t:kexpr list)`;
     `interp S cval env(source_readAt d h)phi rho`;`0`;`rho:num->V`]SOURCE_INST_CONS_VALUES) THEN
    REWRITE_TAC[LENGTH_MAP;ADD_CLAUSES;INSTE_ZERO_FUN];REWRITE_TAC[]]);;
let source_field_parameter_values_theorems=[
 "SOURCE_INST_FIELDS_BOUNDS",SOURCE_INST_FIELDS_BOUNDS;
 "SOURCE_SPECIALIZE_FIELDS_LENGTH",SOURCE_SPECIALIZE_FIELDS_LENGTH;
 "SOURCE_INST_CONS_VALUES",SOURCE_INST_CONS_VALUES;
 "SOURCE_SPECIALIZED_FIELDS_FIT",SOURCE_SPECIALIZED_FIELDS_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FIELD PARAMETER VALUES VERIFIED] %s\n%!" name)source_field_parameter_values_theorems;;
