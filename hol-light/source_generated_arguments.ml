(* Source-generated variables recover the exact ordered values supplied to
   a rule. Field annotations are erased only by the existing closed reader. *)
open Con_leche;;
open Source_opened_placeholders;;
open Source_canonical_erasure;;
open Source_prefix_values;;
let SOURCE_OPEN_PHS_EL = prove
 (`!n d i. i<n ==> EL i(source_openPhs n d)=EFVar(d+i)(ESort LZero)`,
  INDUCT_TAC THENL [REWRITE_TAC[LT];ALL_TAC] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  ASM_SIMP_TAC[SOURCE_OPEN_PHS;EL;HD;TL;ADD_CLAUSES;LT_SUC] THEN ASM_MESON_TAC[ADD_CLAUSES]);;
let SOURCE_READ_VARIABLE_VALUE = prove
 (`!values S cval env phi rho i ty. i<LENGTH(values:V list) ==>
   interp S cval env(source_readAt(LENGTH values)(EFVar i ty))phi(source_consValues values rho)=EL i values`,
  SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;interp;ADD_CLAUSES;SOURCE_CONS_VALUES_INDEX]);;
let SOURCE_OPEN_PIS_FIELD_VALUES = prove
 (`!n e d fvs body values S cval env phi rho.
   source_openPisAtFvars n e d=SOME(fvs,body) /\ LENGTH(values:V list)=n ==>
   MAP(\v. interp S cval env(source_readAt(d+n)v)phi(source_consValues values rho))fvs=values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP source_eraseFVarTys fvs=source_openPhs n d` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_ERASED_VARIABLES];ALL_TAC] THEN
  SUBGOAL_THEN `MAP(\v. interp S cval env(source_readAt(d+n)v)phi(source_consValues values rho))fvs=
   MAP(\v. interp S cval env(source_readAt(d+n)v)phi(source_consValues values rho))(source_openPhs n d)` SUBST1_TAC THENL
   [GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)[GSYM(ASSUME `MAP source_eraseFVarTys fvs=source_openPhs n d`)] THEN
    REWRITE_TAC[GSYM MAP_o;o_DEF;SOURCE_READ_AT;SOURCE_ERASE_CLOSEN];ALL_TAC] THEN
  REWRITE_TAC[LIST_EQ;LENGTH_MAP;SOURCE_OPEN_PHS_LENGTH] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EL_MAP;SOURCE_OPEN_PHS_LENGTH;SOURCE_OPEN_PHS_EL;SOURCE_READ_AT;SOURCE_CLOSEN;
    interp;ADD_CLAUSES;SOURCE_BLOCK_HOLE_INDEX] THEN
  ASM_MESON_TAC[SOURCE_CONS_VALUES_INDEX]);;
let SOURCE_SLOT_PREFIX_VALUE = prove
 (`!g slot prefix extra S cval env phi rho.
   source_genNumParams g+slot<LENGTH(prefix:V list) ==>
   interp S cval env(source_readAt(LENGTH prefix+LENGTH extra)(source_slotVar g slot))phi
    (source_consValues(APPEND prefix extra)rho)=EL(source_genNumParams g+slot)prefix`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_SLOT_VAR;GSYM LENGTH_APPEND] THEN
  SUBGOAL_THEN `source_genNumParams g+slot<LENGTH(APPEND(prefix:V list)extra)` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND] THEN ASM_MESON_TAC[LTE_TRANS;LE_ADD];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_READ_VARIABLE_VALUE;EL_APPEND]);;
let source_generated_arguments_theorems=[
 "SOURCE_OPEN_PHS_EL",SOURCE_OPEN_PHS_EL;
 "SOURCE_READ_VARIABLE_VALUE",SOURCE_READ_VARIABLE_VALUE;
 "SOURCE_OPEN_PIS_FIELD_VALUES",SOURCE_OPEN_PIS_FIELD_VALUES;
 "SOURCE_SLOT_PREFIX_VALUE",SOURCE_SLOT_PREFIX_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE GENERATED ARGUMENTS VERIFIED] %s\n%!" name)source_generated_arguments_theorems;;
