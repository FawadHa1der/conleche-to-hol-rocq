(* The executed N2 guard and terminal sort make the entire instantiated
   annotation independent of recursive hole values. Extending the stack
   preserves this fact because the annotation has its original scope. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_nest_syntax;;
open Source_block_shape;;
open Source_nest_context;;
open Source_container_index_holes;;
open Source_hole_closing;;
open Source_hole_frames;;
let SOURCE_NEST_OCC_PI_BINDERS = prove
 (`!e names lo hi. source_nestOcc names lo hi e <=>
   EX(source_nestOcc names lo hi)(FST(source_piBinders e)) \/
   source_nestOcc names lo hi(SND(source_piBinders e))`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PI_BINDERS;FST;SND;EX;SOURCE_NEST_OCC] THEN MESON_TAC[]);;
let SOURCE_NEST_INSTANCE_NO_OCC = prove
 (`!ctx hi key ni ty. source_nestInstType ctx hi key=INR(ni,ty) ==>
   ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi ty`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`hi:num`;`key:source_nest_key`;`ni:num`;`ty:kexpr`]SOURCE_NEST_INDEX_GUARD) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`hi:num`;`key:source_nest_key`;`ni:num`;`ty:kexpr`]SOURCE_NEST_INST_TYPE_SORT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(CONJUNCTS_THEN2(K ALL_TAC)(X_CHOOSE_THEN `s:klevel` STRIP_ASSUME_TAC))] THEN
  ONCE_REWRITE_TAC[SOURCE_NEST_OCC_PI_BINDERS] THEN
  REWRITE_TAC[ASSUME `~EX(source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi)(FST(source_piBinders ty))`;
   ASSUME `SND(source_piBinders ty)=ESort s`;SOURCE_NEST_OCC]);;
let SOURCE_NEST_OCC_BOUND_EXTENSION = prove
 (`!e names lo hi hi'. source_fvarRange e<=hi /\ hi<=hi' ==>
   (source_nestOcc names lo hi' e <=> source_nestOcc names lo hi e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_NEST_OCC;UC_MAX_LE;LE_0;LE_SUC_LT] THEN
  MESON_TAC[LTE_TRANS]);;
let SOURCE_NEST_INSTANCE_READING_AGREEMENT = prove
 (`!S cval env phi ctx hi key ni ty d upper rho rho'.
   source_nestInstType ctx hi key=INR(ni,ty) /\ source_fvarRange ty<=hi /\ source_bvarBound ty=0 /\
   hi<=upper /\ upper<=d /\
   source_agreeOff(source_closedHoles d(source_ctxNumParams ctx)upper)rho rho' ==>
   interp S cval env(source_readAt d ty)phi rho=interp S cval env(source_readAt d ty)phi rho'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)upper ty` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ty:kexpr`;`source_ctxNames ctx`;`source_ctxNumParams ctx`;`hi:num`;`upper:num`]
     SOURCE_NEST_OCC_BOUND_EXTENSION) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC SOURCE_NEST_INSTANCE_NO_OCC THEN MAP_EVERY EXISTS_TAC[`key:source_nest_key`;`ni:num`] THEN
    FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_NO_HOLES_READING THEN
  EXISTS_TAC `source_closedHoles d(source_ctxNumParams ctx)upper` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_READ_NO_HOLES THEN EXISTS_TAC `source_ctxNames ctx` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MP_TAC(ASSUME `source_fvarRange ty<=hi`) THEN MP_TAC(ASSUME `hi<=upper`) THEN MP_TAC(ASSUME `upper<=d`) THEN
    MESON_TAC[LE_TRANS];FIRST_ASSUM ACCEPT_TAC]);;
let source_nested_type_hole_independence_theorems=[
 "SOURCE_NEST_OCC_PI_BINDERS",SOURCE_NEST_OCC_PI_BINDERS;
 "SOURCE_NEST_INSTANCE_NO_OCC",SOURCE_NEST_INSTANCE_NO_OCC;
 "SOURCE_NEST_OCC_BOUND_EXTENSION",SOURCE_NEST_OCC_BOUND_EXTENSION;
 "SOURCE_NEST_INSTANCE_READING_AGREEMENT",SOURCE_NEST_INSTANCE_READING_AGREEMENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED TYPE HOLE INDEPENDENCE VERIFIED] %s\n%!" name)source_nested_type_hole_independence_theorems;;
