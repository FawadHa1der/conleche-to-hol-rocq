(* A concrete currying operation over the exact generated recursor
   telescope. Its leaf is supplied by the constructor-case construction. *)
open Con_leche;;
open Source_ready_recursor_bounds;;
open Source_hole_values;;
open Source_reading_telescope;;
let SOURCE_RECURSOR_FIELDS = new_definition
 `source_recursorFields g fvs major=source_readFields 0
   (APPEND(source_genPrefix g)(APPEND(MAP source_fvarTypeD fvs)[major]))`;;
let SOURCE_RECURSOR_RESULT = new_definition
 `source_recursorResult g c fvs major=source_readAt
   (LENGTH(APPEND(source_genPrefix g)(APPEND(MAP source_fvarTypeD fvs)[major])))
   (mkAppN(source_motVar g c)(APPEND fvs[EFVar(LENGTH(source_genPrefix g)+LENGTH fvs)major]))`;;
let SOURCE_RECURSOR_VALUE = new_definition
 `source_recursorValue S cval env phi rho g fvs major step=
   source_holeFamily S cval env phi rho(source_recursorFields g fvs major)step`;;
let SOURCE_READY_RECURSOR_READING = prove
 (`!g c s fvs major ty. source_generationReady g /\ source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\ source_classGenRecTy g c=SOME ty ==>
   source_readAt 0 ty=source_mkPis(source_recursorFields g fvs major)(source_recursorResult g c fvs major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty=source_closeTelescope(APPEND(source_genPrefix g)(APPEND(MAP source_fvarTypeD fvs)[major]))0
    (mkAppN(source_motVar g c)(APPEND fvs[EFVar(LENGTH(source_genPrefix g)+LENGTH fvs)major]))` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[SOURCE_GEN_REC_TY_RUN;injectivity "option";PAIR_EQ];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RECURSOR_FIELDS;SOURCE_RECURSOR_RESULT] THEN
  MATCH_MP_TAC(REWRITE_RULE[ADD_CLAUSES](SPECL[
   `APPEND(source_genPrefix g)(APPEND(MAP source_fvarTypeD fvs)[major])`;`0`;
   `mkAppN(source_motVar g c)(APPEND fvs[EFVar(LENGTH(source_genPrefix g)+LENGTH fvs)major])`]SOURCE_READ_CLOSE_TELESCOPE_BOUNDS)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_READY_RECURSOR_TELESCOPE THEN MAP_EVERY EXISTS_TAC[`c:num`;`s:num`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_READY_RECURSOR_RESULT_BOUNDS THEN EXISTS_TAC `s:num` THEN ASM_REWRITE_TAC[]]);;
let SOURCE_READY_RECURSOR_VALUE_MEMBER = prove
 (`!S cval env phi rho g c s fvs major ty step.
   SetTheory S /\ source_generationReady g /\ source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\ source_classGenRecTy g c=SOME ty /\
   GradedDenoted S cval env(source_readAt 0 ty)phi rho /\
   (!values. source_spineFit S cval env phi rho(source_recursorFields g fvs major)values ==>
     st_mem S(step values)(interp S cval env(source_recursorResult g c fvs major)phi(source_consValues values rho))) ==>
   st_mem S(source_recursorValue S cval env phi rho g fvs major step)
    (interp S cval env(source_readAt 0 ty)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readAt 0 ty=source_mkPis(source_recursorFields g fvs major)(source_recursorResult g c fvs major)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_READY_RECURSOR_READING THEN EXISTS_TAC `s:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_RECURSOR_VALUE] THEN MATCH_MP_TAC SOURCE_HOLE_FAMILY_TYPE_MEMBER THEN
  ASM_MESON_TAC[]);;
let SOURCE_RECURSOR_VALUE_APP = prove
 (`!S cval env phi rho g fvs major step values.
   SetTheory S /\ source_spineFit S cval env phi rho(source_recursorFields g fvs major)values ==>
   spine_apps S(source_recursorValue S cval env phi rho g fvs major step)values=step values`,
  REWRITE_TAC[SOURCE_RECURSOR_VALUE] THEN SIMP_TAC[SOURCE_HOLE_FAMILY_APP]);;
let source_recursor_value_theorems=[
 "SOURCE_READY_RECURSOR_READING",SOURCE_READY_RECURSOR_READING;
 "SOURCE_READY_RECURSOR_VALUE_MEMBER",SOURCE_READY_RECURSOR_VALUE_MEMBER;
 "SOURCE_RECURSOR_VALUE_APP",SOURCE_RECURSOR_VALUE_APP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Open theorem in "^name);
 Printf.printf "[SOURCE RECURSOR VALUE VERIFIED] %s\n%!" name)source_recursor_value_theorems;;
