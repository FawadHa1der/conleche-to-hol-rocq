(* Graded dependent telescopes construct the actual satisfying contexts
   for their fitting value lists. *)
open Con_leche;;
open Graded_context;;
open Source_context;;
open Source_block_shape;;
open Source_hole_spines;;
open Source_normal_fields;;
let SOURCE_GRADED_TELESCOPE_FIELDS = prove
 (`!fs S cval env phi rho body. GradedDenoted S cval env(source_mkPis fs body)phi rho ==>
   source_goodFields S cval env phi rho fs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_MK_PIS;SOURCE_GOOD_FIELDS] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[GradedDenoted;SOURCE_GRADEDTY] THEN ASM_MESON_TAC[]);;
let SOURCE_GRADED_TELESCOPE_TAIL = prove
 (`!fs S cval env phi rho body xs. source_gradedTy S cval env phi rho(source_mkPis fs body) /\
   source_spineFit S cval env phi rho fs xs ==>
   source_gradedTy S cval env phi(source_consValues xs rho)body`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_MK_PIS;SOURCE_SPINE_FIT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_CONS_VALUES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;SOURCE_CONS_VALUES;SOURCE_MK_PIS;SOURCE_GRADEDTY;GradedDenoted] THEN
  ASM_MESON_TAC[SOURCE_GRADEDTY]);;
let SOURCE_GSAT_TELESCOPE = prove
 (`!fs S cval env phi rho Gamma xs. GSat S cval env Gamma phi rho /\
   source_goodFields S cval env phi rho fs /\ source_spineFit S cval env phi rho fs xs ==>
   GSat S cval env(APPEND(REVERSE fs)Gamma)phi(source_consValues xs rho)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_SPINE_FIT;REVERSE;APPEND] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_CONS_VALUES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;SOURCE_GOOD_FIELDS;SOURCE_CONS_VALUES;REVERSE;GSYM APPEND_ASSOC;APPEND] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[GSAT_CONS] THEN ASM_MESON_TAC[SOURCE_GRADEDTY]);;
let source_telescope_context_theorems = [
 "SOURCE_GRADED_TELESCOPE_FIELDS",SOURCE_GRADED_TELESCOPE_FIELDS;
 "SOURCE_GRADED_TELESCOPE_TAIL",SOURCE_GRADED_TELESCOPE_TAIL;
 "SOURCE_GSAT_TELESCOPE",SOURCE_GSAT_TELESCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE TELESCOPE CONTEXT VERIFIED] %s\n%!" name)source_telescope_context_theorems;;
