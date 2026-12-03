(* The body actually stored by the projection generator denotes the raw
   selected constructor field under actual parameters and projected prefixes.
   The equation applies to erased carriers too; it assumes no field typing. *)
open Con_leche;;
open Spine_model;;
open Source_nest_context;;
open Source_defeq_body;;
open Source_hole_spines;;
open Source_projection_syntax;;
open Source_projection_body_traversal;;
open Source_projection_reading;;
open Source_projection_parameter_frame;;
open Source_projection_substitution_chain;;
open Source_projection_generator_prefix;;
open Source_projection_raw_bodies;;
let SOURCE_STRUCT_PROJECTION_RAW_READING = prove
 (`!S cval env phi rho t np nf cty bodies i ds raw tail ps major.
   source_structProjBodies t np nf cty=SOME bodies /\ i<nf /\ LENGTH(ps:V list)=np /\
   source_stripPis(np+i)cty=SOME(ds,EForall raw tail) /\ ~source_hasFvar raw /\
   (!j. j<i ==> ?entry. Env_findProj env t j=SOME entry) ==>
   interp S cval env(source_getDefault bodies i(EBVar 0))phi(source_projectionBodyRho ps major rho)=
    interp S cval env raw phi(source_consValues(APPEND ps(source_projectionSpineValues S 0 i major))
      (source_projectionBodyRho ps major rho)) /\
   (GradedDenoted S cval env(source_getDefault bodies i(EBVar 0))phi(source_projectionBodyRho ps major rho) <=>
    GradedDenoted S cval env raw phi(source_consValues(APPEND ps(source_projectionSpineValues S 0 i major))
      (source_projectionBodyRho ps major rho)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `args=APPEND(source_structProjPs np)(source_projectionArguments t 0 i)` THEN
  SUBGOAL_THEN `LENGTH(args:kexpr list)=np+i` ASSUME_TAC THENL
   [EXPAND_TAC "args" THEN REWRITE_TAC[LENGTH_APPEND;SOURCE_STRUCT_PROJ_PS;
     LENGTH_MAP;LENGTH_LIST_OF_SEQ;SOURCE_PROJECTION_ARGUMENTS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `?tail'. source_instPisAtLift args cty=SOME(EForall(EL i bodies)tail')`
   (X_CHOOSE_THEN `tail':kexpr` ASSUME_TAC) THENL
   [EXPAND_TAC "args" THEN MATCH_MP_TAC SOURCE_STRUCT_PROJ_BODIES_PREFIX THEN
    EXISTS_TAC `nf:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_instPisAtLift args cty=SOME(source_projectionArgsLift args 0(EForall raw tail))`
   ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INST_PIS_AT_LIFT_RAW_TAIL THEN EXISTS_TAC `ds:kexpr list` THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `EL i(bodies:kexpr list)=source_projectionArgsLift args 0 raw` ASSUME_TAC THENL
   [MP_TAC(TRANS
      (SYM(ASSUME `source_instPisAtLift args cty=SOME(EForall(EL i bodies)tail')`))
      (ASSUME `source_instPisAtLift args cty=SOME(source_projectionArgsLift args 0(EForall raw tail))`)) THEN
    REWRITE_TAC[SOURCE_PROJECTION_ARGS_LIFT_FORALL;injectivity "option";injectivity "kexpr"] THEN
    MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`i:num`;`t:kname`;`0`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`source_projectionBodyRho(ps:V list)(major:V)(rho:num->V)`]
    SOURCE_PROJECTION_ARGUMENTS_VALUES) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES;SOURCE_PROJECTION_BODY_RHO_MAJOR] THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP(\a. interp S cval env a phi(source_projectionBodyRho ps major rho))args=
    APPEND ps(source_projectionSpineValues S 0 i major)` ASSUME_TAC THENL
   [EXPAND_TAC "args" THEN ASM_SIMP_TAC[MAP_APPEND;SOURCE_STRUCT_PROJECTION_PARAMETERS];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. ~source_hasFvar a /\
    GradedDenoted S cval env a phi(source_projectionBodyRho ps major rho))args` ASSUME_TAC THENL
   [EXPAND_TAC "args" THEN ASM_REWRITE_TAC[ALL_APPEND;SOURCE_STRUCT_PROJECTION_PARAMETERS_GRADED];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(bodies:kexpr list)=nf` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PROJ_BODIES_LENGTH THEN
    MAP_EVERY EXISTS_TAC[`t:kname`;`np:num`;`cty:kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`args:kexpr list`;`raw:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`source_projectionBodyRho(ps:V list)(major:V)(rho:num->V)`;`[]:V list`]
    SOURCE_PROJECTION_ARGS_LIFT_READING) THEN
  ASM_REWRITE_TAC[LENGTH;SOURCE_CONS_VALUES] THEN
  ASM_SIMP_TAC[SOURCE_GET_DEFAULT]);;
let source_projection_raw_reading_theorems=[
 "SOURCE_STRUCT_PROJECTION_RAW_READING",SOURCE_STRUCT_PROJECTION_RAW_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION RAW READING VERIFIED] %s\n%!" name)source_projection_raw_reading_theorems;;
