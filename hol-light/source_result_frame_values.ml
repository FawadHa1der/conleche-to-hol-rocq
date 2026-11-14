(* Values inserted after the raw parameter frame are irrelevant to a
   bounded return expression. This removes the temporary member-hole slots. *)
open Con_leche;;
open Source_result_parameter_indices;;
open Source_closed_field_weakening;;
let SOURCE_SHIFT_CONS_VALUES_UNDER = prove
 (`!xs amount k rho. shiftE amount(k+LENGTH(xs:V list))(source_consValues xs rho)=
   source_consValues xs(shiftE amount k rho)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CONS_VALUES;LENGTH;ADD_CLAUSES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL[`amount:num`;`SUC k`;`vpush(h:V)(rho:num->V)`]) THEN
  REWRITE_TAC[SOURCE_CONS_VALUES;LENGTH;ADD_CLAUSES;GSYM VPUSH_SHIFTE_FUN]);;
let SOURCE_INSERTED_RESULT_VALUE = prove
 (`!e d extra xs S cval env phi rho.
   source_fvarRange e<=d /\ source_bvarBound e<=LENGTH(xs:V list) ==>
   interp S cval env(source_closeN(d+LENGTH extra)(LENGTH xs)e)phi(source_consValues xs(source_consValues extra rho))=
   interp S cval env(source_closeN d(LENGTH xs)e)phi(source_consValues xs rho)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[SOURCE_CLOSE_ADD;INTERP_LIFTN] THEN
  MP_TAC(SPECL[`xs:V list`;`LENGTH(extra:V list)`;`0`;`source_consValues(extra:V list)(rho:num->V)`]
   SOURCE_SHIFT_CONS_VALUES_UNDER) THEN REWRITE_TAC[ADD_CLAUSES;SOURCE_SHIFT_CONS_VALUES] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;
let SOURCE_INSERTED_RETURN_VALUES = prove
 (`!e np d extra xs S cval env phi rho.
   source_fvarRange e<=d /\ source_bvarBound e<=LENGTH(xs:V list) ==>
   MAP(\a. interp S cval env(source_closeN(d+LENGTH extra)(LENGTH xs)a)phi(source_consValues xs(source_consValues extra rho)))
    (source_drop np(getAppArgs e))=
   MAP(\a. interp S cval env(source_closeN d(LENGTH xs)a)phi(source_consValues xs rho))(source_drop np(getAppArgs e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_INSERTED_RESULT_VALUE THEN
  SUBGOAL_THEN `MEM a(getAppArgs e)` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_TAKE_DROP;MEM_APPEND];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_APP_ARGS_RANGE;SOURCE_APP_ARGS_BVAR_BOUND;ALL_MEM]);;
let source_result_frame_values_theorems=[
 "SOURCE_SHIFT_CONS_VALUES_UNDER",SOURCE_SHIFT_CONS_VALUES_UNDER;
 "SOURCE_INSERTED_RESULT_VALUE",SOURCE_INSERTED_RESULT_VALUE;
 "SOURCE_INSERTED_RETURN_VALUES",SOURCE_INSERTED_RETURN_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESULT FRAME VALUES VERIFIED] %s\n%!" name)source_result_frame_values_theorems;;
