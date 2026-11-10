(* Stored projection laws survive fresh constant installation. Resolved former
   and constructor names prevent the new constant from changing table heads. *)
open Con_leche;;
open Recursor_transfer;;
open Source_nat_growth;;
open Source_reduce_retained;;
open Source_projection_frames;;
open Source_projection_types;;
open Source_projection_fields;;
let SOURCE_PROJECTION_NAMES = new_definition
 `source_projectionNames env <=> !sn i entry. Env_findProj env sn i=SOME entry ==>
   ~(Env_find env sn=NONE) /\ ~(Env_find env(source_pe_ctor entry)=NONE)`;;
let SOURCE_PROJECTION_NAMES_EMPTY = prove
 (`source_projectionNames Env_empty`,
  REWRITE_TAC[SOURCE_PROJECTION_NAMES;ENV_EMPTY;ENV_FINDPROJ;env_tables;find_proj;distinctness "option"]);;
let SOURCE_PROJECTION_NAMES_FRESH = prove
 (`!env ci. source_projectionNames env /\ Env_find env(ci_name ci)=NONE ==>
   source_projectionNames(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REWRITE_TAC[SOURCE_PROJECTION_NAMES;ENV_FINDPROJ;env_tables;ENV_FIND;env_consts;find_const] THEN
  MESON_TAC[distinctness "option"]);;
let SOURCE_PROJECTION_HEAD_FRESH = prove
 (`!S cval env ci w n us phi. Env_find env(ci_name ci)=NONE /\ ~(Env_find env n=NONE) ==>
   source_projectionHead S(extend_cval(ci_name ci)w cval)(MK_env(CONS ci(env_consts env))(env_tables env))phi n us=
   source_projectionHead S cval env phi n us`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PROJECTION_HEAD] THEN
  MATCH_MP_TAC SOURCE_CONSTANT_OTHER_EXTENSION THEN ASM_MESON_TAC[]);;
let SOURCE_PROJECTION_SCOPE_FRESH = prove
 (`!env ci. source_projectionScoped(MK_env(CONS ci(env_consts env))(env_tables env)) <=> source_projectionScoped env`,
  REWRITE_TAC[SOURCE_PROJECTION_SCOPED;ENV_FINDPROJ;env_tables]);;
let SOURCE_PROJECTION_TYPES_FRESH = prove
 (`!S cval env ci w. source_projectionNames env /\ source_projectionTypes S cval env /\ Env_find env(ci_name ci)=NONE ==>
   source_projectionTypes S(extend_cval(ci_name ci)w cval)(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PROJECTION_TYPES;ENV_FINDPROJ;env_tables] THEN
  MAP_EVERY X_GEN_TAC [`sn:kname`;`i:num`;`entry:proj_entry`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `Env_findProj env sn i=SOME entry` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ENV_FINDPROJ];ALL_TAC] THEN
  SUBGOAL_THEN `~(Env_find env sn=NONE)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PROJECTION_NAMES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_SIMP_TAC[SOURCE_PROJECTION_HEAD_FRESH] THEN DISCH_TAC THEN
  SUBGOAL_THEN `GradedDenoted S cval env(source_projectionBody entry us)phi(source_projectionBodyRho ps major rho) /\
   st_IsTy S(interp S cval env(source_projectionBody entry us)phi(source_projectionBodyRho ps major rho)) /\
   st_mem S(st_field S(SUC i)major)(interp S cval env(source_projectionBody entry us)phi(source_projectionBodyRho ps major rho))`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_PROJECTION_TYPES];ALL_TAC] THEN
  ASM_SIMP_TAC[GRADED_EXTEND;GRADED_INTERP_EXTEND]);;
let SOURCE_PROJECTION_FIELDS_FRESH = prove
 (`!S cval env ci w. source_projectionNames env /\ source_projectionFields S cval env /\ Env_find env(ci_name ci)=NONE ==>
   source_projectionFields S(extend_cval(ci_name ci)w cval)(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PROJECTION_FIELDS;ENV_FINDPROJ;env_tables] THEN
  MAP_EVERY X_GEN_TAC [`sn:kname`;`i:num`;`entry:proj_entry`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `Env_findProj env sn i=SOME entry` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ENV_FINDPROJ];ALL_TAC] THEN
  SUBGOAL_THEN `~(Env_find env(source_pe_ctor entry)=NONE)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PROJECTION_NAMES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_SIMP_TAC[SOURCE_PROJECTION_HEAD_FRESH] THEN ASM_MESON_TAC[SOURCE_PROJECTION_FIELDS]);;
let source_projection_persistence_theorems = [
 "SOURCE_PROJECTION_NAMES_EMPTY",SOURCE_PROJECTION_NAMES_EMPTY;
 "SOURCE_PROJECTION_NAMES_FRESH",SOURCE_PROJECTION_NAMES_FRESH;
 "SOURCE_PROJECTION_HEAD_FRESH",SOURCE_PROJECTION_HEAD_FRESH;
 "SOURCE_PROJECTION_SCOPE_FRESH",SOURCE_PROJECTION_SCOPE_FRESH;
 "SOURCE_PROJECTION_TYPES_FRESH",SOURCE_PROJECTION_TYPES_FRESH;
 "SOURCE_PROJECTION_FIELDS_FRESH",SOURCE_PROJECTION_FIELDS_FRESH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTION PERSISTENCE VERIFIED] %s\n%!" name)source_projection_persistence_theorems;;
