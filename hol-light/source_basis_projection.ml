(* Actual accepted basis installation retains all previously installed field
   typing and constructor projection equations. *)
open Con_leche;;
open Recursor_transfer;;
open Source_basis_native;;
open Source_result_geometry;;
open Source_projection_persistence;;
open Source_basis_heads;;
let SOURCE_BASIS_PROJECTION_NAMES = prove
 (`!env kind out. source_projectionNames env /\ source_checkBasis env kind=INR out ==> source_projectionNames out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `env_tables out=env_tables env /\ source_presentGrowth env out` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BASIS_RESULT_GEOMETRY];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_PROJECTION_NAMES;ENV_FINDPROJ] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_PROJECTION_NAMES;SOURCE_PRESENT_GROWTH;ENV_FINDPROJ]);;
let SOURCE_BASIS_PROJECTION_SCOPE = prove
 (`!env kind out. source_projectionScoped env /\ source_checkBasis env kind=INR out ==> source_projectionScoped out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `env_tables out=env_tables env` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_BASIS_RESULT_GEOMETRY];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_PROJECTION_SCOPED;ENV_FINDPROJ] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_PROJECTION_SCOPED;ENV_FINDPROJ]);;
let SOURCE_BASIS_PROJECTION_FIELDS = prove
 (`!kind S cval env out. source_projectionNames env /\ source_projectionFields S cval env /\ source_checkBasis env kind=INR out ==>
   source_projectionFields S(source_basisReading kind S cval)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `env_tables out=env_tables env` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_BASIS_RESULT_GEOMETRY];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_PROJECTION_FIELDS] THEN MAP_EVERY X_GEN_TAC[`sn:kname`;`i:num`;`entry:proj_entry`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `Env_findProj env sn i=SOME entry /\ ~(Env_find env(source_pe_ctor entry)=NONE)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PROJECTION_NAMES;ENV_FINDPROJ];ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_SIMP_TAC[SOURCE_BASIS_OLD_HEAD] THEN
  UNDISCH_TAC `source_projectionFields S cval env` THEN REWRITE_TAC[SOURCE_PROJECTION_FIELDS] THEN
  DISCH_THEN(MP_TAC o SPECL[`sn:kname`;`i:num`;`entry:proj_entry`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_ACCEPT_TAC);;
let SOURCE_BASIS_PROJECTION_TYPES = prove
 (`!kind S cval env out. source_projectionNames env /\ source_projectionTypes S cval env /\ source_checkBasis env kind=INR out ==>
   source_projectionTypes S(source_basisReading kind S cval)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `env_tables out=env_tables env /\ GradedTransfer S cval env(source_basisReading kind S cval)out` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BASIS_RESULT_GEOMETRY;SOURCE_BASIS_TRANSFER];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_PROJECTION_TYPES] THEN MAP_EVERY X_GEN_TAC[`sn:kname`;`i:num`;`entry:proj_entry`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `Env_findProj env sn i=SOME entry /\ ~(Env_find env sn=NONE)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PROJECTION_NAMES;ENV_FINDPROJ];ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_SIMP_TAC[SOURCE_BASIS_OLD_HEAD] THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedDenoted S cval env(source_projectionBody entry us)phi(source_projectionBodyRho ps major rho) /\
   st_IsTy S(interp S cval env(source_projectionBody entry us)phi(source_projectionBodyRho ps major rho)) /\
   st_mem S(st_field S(SUC i)major)(interp S cval env(source_projectionBody entry us)phi(source_projectionBodyRho ps major rho))`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_PROJECTION_TYPES];ALL_TAC] THEN
  ASM_MESON_TAC[GradedTransfer]);;
let source_basis_projection_theorems = [
 "SOURCE_BASIS_PROJECTION_NAMES",SOURCE_BASIS_PROJECTION_NAMES;
 "SOURCE_BASIS_PROJECTION_SCOPE",SOURCE_BASIS_PROJECTION_SCOPE;
 "SOURCE_BASIS_PROJECTION_FIELDS",SOURCE_BASIS_PROJECTION_FIELDS;
 "SOURCE_BASIS_PROJECTION_TYPES",SOURCE_BASIS_PROJECTION_TYPES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BASIS PROJECTION VERIFIED] %s\n%!" name)source_basis_projection_theorems;;
