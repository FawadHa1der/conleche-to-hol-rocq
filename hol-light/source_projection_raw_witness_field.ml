(* A fitted closed constructor telescope supplies the selected raw field
   and its grading at the actual preceding witness values. Its unused base
   valuation may be replaced by the projection body's arbitrary tail. *)
open Con_leche;;
open Source_context;;
open Source_value_install;;
open Source_former_parameters;;
open Source_hole_spines;;
open Source_closed_field_weakening;;
open Source_raw_field_base;;
open Source_telescope_context;;
open Source_sequential_grading;;
open Source_prefix_membership;;
open Source_fitted_ih_prefix;;
open Source_partial_field_reading;;
open Source_prefix_reading_grading;;
let SOURCE_PROJECTION_RAW_WITNESS_FIELD = prove
 (`!S cval env phi base rho fs result values k.
   source_fvarRange(source_mkPis fs result)=0 /\
   source_bvarBound(source_mkPis fs result)=0 /\
   GradedDenoted S cval env(source_mkPis fs result)phi base /\
   source_spineFit S cval env phi base fs values /\ k<LENGTH(fs:kexpr list) ==>
   source_fvarRange(EL k fs)=0 /\ source_bvarBound(EL k fs)<=k /\
   source_gradedTy S cval env phi(source_consValues(source_take k values)rho)(EL k fs) /\
   st_mem S(EL k values)
    (interp S cval env(EL k fs)phi(source_consValues(source_take k values)rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_goodFields S cval env phi base fs` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_TELESCOPE_FIELDS THEN
    EXISTS_TAC `result:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawTelescopeBounds 0 0 fs` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_MK_PIS_FIELD_BOUNDS THEN
    EXISTS_TAC `result:kexpr` THEN ASM_REWRITE_TAC[LE_REFL];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(EL k fs)=0 /\ source_bvarBound(EL k fs)<=k`
   STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`fs:kexpr list`;`0`;`0`;`k:num`]SOURCE_RAW_TELESCOPE_EL_BOUNDS) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES;LE];ALL_TAC] THEN
  SUBGOAL_THEN `looseBVarsBounded k(EL k fs)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_BOUND_LEGACY THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_take k(values:V list))=k` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_TAKE_LENGTH_EQ THEN
    ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;LT_IMP_LE];ALL_TAC] THEN
  SUBGOAL_THEN `!i. i<k ==>
    source_consValues(source_take k(values:V list))rho i=
    source_consValues(source_take k values)base i` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_take k(values:V list)`;`0`;`rho:num->V`;`base:num->V`]
      SOURCE_CONS_AGREE_BELOW) THEN ASM_REWRITE_TAC[LT;ADD_CLAUSES];ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S cval env phi
    (source_consValues(source_take k values)base)(EL k fs)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GOOD_FIELDS_PREFIX_GRADE THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_SPINE_FIT_TAKE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S(EL k values)
    (interp S cval env(EL k fs)phi(source_consValues(source_take k values)base))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_SPINE_FIT_ENTRY THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env(EL k fs)phi(source_consValues(source_take k values)rho)=
    interp S cval env(EL k fs)phi(source_consValues(source_take k values)base)` ASSUME_TAC THENL
   [MATCH_MP_TAC INTERP_CLOSED THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `(GradedDenoted S cval env(EL k fs)phi(source_consValues(source_take k values)rho) <=>
    GradedDenoted S cval env(EL k fs)phi(source_consValues(source_take k values)base))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_BOUND_AGREE THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_GRADEDTY] THEN ASM_MESON_TAC[SOURCE_GRADEDTY]);;
let source_projection_raw_witness_field_theorems=[
 "SOURCE_PROJECTION_RAW_WITNESS_FIELD",SOURCE_PROJECTION_RAW_WITNESS_FIELD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION RAW WITNESS FIELD VERIFIED] %s\n%!" name)source_projection_raw_witness_field_theorems;;
