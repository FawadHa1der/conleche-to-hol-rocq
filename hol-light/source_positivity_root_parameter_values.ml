(* The actual ancestor readback keeps the original parameter coordinates.
   Admissible valuations may vary every recursive hole while retaining
   exactly the parameter vector read by the executing generated caller. *)
open Con_leche;;
open Source_root_readback_identity;;
open Source_ordinary_hole_restoration;;
open Source_positivity_readback_context;;
open Source_partial_reading;;
open Source_hole_closing;;
open Source_hole_frames;;
open Source_nest_records;;
open Source_syntax;;
let SOURCE_POS_ROOT_PARAMETER_VALUES = prove
 (`!S cval env phi ctx prog holes dt target sigma.
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx /\
   source_agreeOff(source_closedHoles(source_hiAt ctx(LENGTH prog))(source_ctxNumParams ctx)
     (source_hiAt ctx(LENGTH prog)))sigma(source_posReadback S cval env phi ctx prog dt target) ==>
   MAP(\a. interp S cval env(source_readAt(source_hiAt ctx(LENGTH prog))a)phi sigma)(source_ctxParams ctx)=
   MAP(\a. interp S cval env(source_readAt dt a)phi target)(source_ctxParams ctx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_ctxParams ctx`;`holes:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;`sigma:num->V`]SOURCE_BOUND_PARAMETER_VALUES) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL[`source_ctxParams ctx`;`holes:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`dt:num`;`target:num->V`]SOURCE_BOUND_PARAMETER_VALUES) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[LIST_EQ;LENGTH_LIST_OF_SEQ;ASSUME `LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx`] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN
  SUBGOAL_THEN `i<source_hiAt ctx(LENGTH(prog:source_nest_hole list))` ASSUME_TAC THENL
   [MP_TAC(ASSUME `i<source_ctxNumParams ctx`) THEN REWRITE_TAC[SOURCE_HI_AT] THEN MESON_TAC[LTE_TRANS;LE_ADD];ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `source_posReadback S cval env phi ctx prog dt target(source_hiAt ctx(LENGTH prog)-1-i)` THEN
  CONJ_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_AGREE_OFF](ASSUME
      `source_agreeOff(source_closedHoles(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))(source_ctxNumParams ctx)
       (source_hiAt ctx(LENGTH prog)))sigma(source_posReadback S cval env phi ctx prog dt target)`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[SOURCE_CLOSED_HOLES] THEN
    ASM_SIMP_TAC[SOURCE_HOLE_REVERSE_INDEX] THEN MP_TAC(ASSUME `i<source_ctxNumParams ctx`) THEN MESON_TAC[NOT_LE];
    REWRITE_TAC[SOURCE_POS_READBACK] THEN
    ASM_SIMP_TAC[SOURCE_READBACK_FRAME_INDEX;SOURCE_PARTIAL_IMAGE;SOURCE_NEST_HOLE_IMG_BELOW;
      SOURCE_READ_AT;SOURCE_CLOSEN;interp;ADD_CLAUSES]]);;
let source_positivity_root_parameter_values_theorems=["SOURCE_POS_ROOT_PARAMETER_VALUES",SOURCE_POS_ROOT_PARAMETER_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY ROOT PARAMETER VALUES VERIFIED] %s\n%!" name)source_positivity_root_parameter_values_theorems;;
