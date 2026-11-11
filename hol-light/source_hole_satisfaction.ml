(* Independent member annotations remain typed when earlier hole values
   are pushed. This constructs the exact opened source context. *)
open Con_leche;;
open Graded_context;;
open Source_syntax;;
open Source_context;;
open Source_hole_spines;;
open Source_hole_telescope;;
open Source_member_holes;;
open Source_ctor_return;;
open Source_variable_context;;
open Source_canonical_context;;
let SOURCE_SHIFT_CONS_VALUES = prove
 (`!xs rho. shiftE(LENGTH xs)0(source_consValues xs rho)=rho`,
  REWRITE_TAC[FUN_EQ_THM;shiftE;LT] THEN MESON_TAC[SOURCE_CONS_VALUES_OUTER;ADD_SYM]);;
let SOURCE_HOLE_LIFT_READ = prove
 (`!d ty extra S cval env phi rho. source_frame d ty ==>
   interp S cval env(source_readAt(d+LENGTH extra)ty)phi(source_consValues extra rho)=
    interp S cval env(source_readAt d ty)phi rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange ty<=d` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSE_ADD;LE_0;INTERP_LIFTN;SOURCE_SHIFT_CONS_VALUES]);;
let SOURCE_HOLE_LIFT_GRADED = prove
 (`!d ty extra S cval env phi rho. source_frame d ty ==>
   (source_gradedTy S cval env phi(source_consValues extra rho)(source_readAt(d+LENGTH extra)ty) <=>
    source_gradedTy S cval env phi rho(source_readAt d ty))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange ty<=d` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSE_ADD;LE_0;SOURCE_GRADEDTY;GRADED_LIFTN;INTERP_LIFTN;SOURCE_SHIFT_CONS_VALUES]);;
let SOURCE_INDEPENDENT_CONTEXT_GSAT = prove
 (`!tys xs S cval env phi rho d extra Gamma.
   GSat S cval env Gamma phi(source_consValues extra rho) /\
   ALL2(\ty x. source_frame d ty /\ source_gradedTy S cval env phi rho(source_readAt d ty) /\
    st_mem S x(interp S cval env(source_readAt d ty)phi rho))tys xs ==>
   GSat S cval env(APPEND(REVERSE(source_readFields(d+LENGTH extra)tys))Gamma)phi
    (source_consValues xs(source_consValues extra rho))`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
    REWRITE_TAC[ALL2;SOURCE_READ_FIELDS;REVERSE;APPEND;SOURCE_CONS_VALUES] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  REWRITE_TAC[ALL2;SOURCE_READ_FIELDS;REVERSE;GSYM APPEND_ASSOC;APPEND;SOURCE_CONS_VALUES] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`a1:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `rho:num->V`;`d:num`;`APPEND(extra:V list)[a0]`;`CONS(source_readAt(d+LENGTH(extra:V list))h)Gamma`]) THEN
  REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES;SOURCE_CONS_VALUES_APPEND;SOURCE_CONS_VALUES] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[GSAT_CONS] THEN
  ASM_MESON_TAC[SOURCE_HOLE_LIFT_READ;SOURCE_HOLE_LIFT_GRADED;SOURCE_GRADEDTY]);;
let SOURCE_HOLE_CONTEXT_GSAT = prove
 (`!vars holes values S cval env phi rho.
   GSat S cval env(source_variableContext vars)phi rho /\
   ALL2(\ty x. source_frame(LENGTH vars)ty /\
    source_gradedTy S cval env phi rho(source_readAt(LENGTH vars)ty) /\
    st_mem S x(interp S cval env(source_readAt(LENGTH vars)ty)phi rho))
      (MAP source_fvarTypeD holes)values ==>
   GSat S cval env(source_variableContext(APPEND vars holes))phi(source_consValues values rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`MAP source_fvarTypeD holes`;`values:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`rho:num->V`;`LENGTH(vars:kexpr list)`;`[]:V list`;`source_variableContext vars`]
    SOURCE_INDEPENDENT_CONTEXT_GSAT) THEN
  ASM_REWRITE_TAC[LENGTH;ADD_CLAUSES;SOURCE_CONS_VALUES] THEN
  REWRITE_TAC[SOURCE_VARIABLE_CONTEXT;MAP_APPEND;SOURCE_READ_FIELDS_APPEND;LENGTH_MAP;ADD_CLAUSES;REVERSE_APPEND]);;
let source_hole_satisfaction_theorems = [
 "SOURCE_SHIFT_CONS_VALUES",SOURCE_SHIFT_CONS_VALUES;
 "SOURCE_HOLE_LIFT_READ",SOURCE_HOLE_LIFT_READ;
 "SOURCE_HOLE_LIFT_GRADED",SOURCE_HOLE_LIFT_GRADED;
 "SOURCE_INDEPENDENT_CONTEXT_GSAT",SOURCE_INDEPENDENT_CONTEXT_GSAT;
 "SOURCE_HOLE_CONTEXT_GSAT",SOURCE_HOLE_CONTEXT_GSAT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOLE SATISFACTION VERIFIED] %s\n%!" name)source_hole_satisfaction_theorems;;
