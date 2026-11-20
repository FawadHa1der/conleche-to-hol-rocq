(* The exact selected motive type is graded at the fitted full prefix. *)
open Con_leche;;
open Source_prefix_type_grading;;
open Source_ready_motive_reading;;
let SOURCE_READY_SELECTED_MOTIVE_GRADE = prove
 (`!g c s S cval env phi rho xs. source_generationReady g /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_goodFields S cval env phi rho(source_readFields 0(source_genPrefix g)) /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))xs ==>
   ?ty. source_motiveTy g c(LENGTH(source_genPrefix g))=SOME ty /\
    source_gradedTy S cval env phi(source_consValues xs rho)(source_readAt(LENGTH(source_genPrefix g))ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`SourceClassRead(source_genSlots g)[]`;`c:num`;`s:num`]SOURCE_MOTIVE_SLOT_KEY) THEN
  ASM_REWRITE_TAC[SOURCE_READ_SLOTS] THEN DISCH_THEN(X_CHOOSE_THEN `key:source_class_key` ASSUME_TAC) THEN
  MP_TAC(SPECL[`SourceClassRead(source_genSlots g)[]`;`c:num`;`s:num`]SOURCE_MOTIVE_SLOT_RANK) THEN
  ASM_REWRITE_TAC[SOURCE_READ_SLOTS] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`]SOURCE_READY_FORMER_RANGE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`s:num`]SOURCE_READY_MAJOR_RANGES) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `source_generationReady g` THEN REWRITE_TAC[SOURCE_GENERATION_READY] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_genNumParams g+s<LENGTH(source_genPrefix g)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`source_genPrefix g`]SOURCE_PREFIX_BINDERS_LENGTH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL];ALL_TAC] THEN
  MP_TAC(SPECL[`source_genPrefix g`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`xs:V list`;`source_genNumParams g+s`]SOURCE_FULL_PREFIX_READING_ENTRY) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_genPrefix g`;`s:num`;`key:source_class_key`;`c:num`]SOURCE_PREFIX_MOTIVE_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `EL(source_genNumParams g+s)(source_genPrefix g)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `source_genNumParams g+s<=LENGTH(source_genPrefix g)` MP_TAC THENL
     [ASM_MESON_TAC[LT_IMP_LE];REWRITE_TAC[LE_EXISTS] THEN DISCH_THEN(X_CHOOSE_THEN `extra:num` ASSUME_TAC)] THEN
    MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`source_genNumParams g+s`;
      `EL(source_genNumParams g+s)(source_genPrefix g)`]SOURCE_MOTIVE_DEPTH) THEN
    ASM_REWRITE_TAC[LE_0] THEN DISCH_THEN(MP_TAC o SPEC `extra:num`) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_FULL_PREFIX_TYPE_GRADED THEN ASM_REWRITE_TAC[]]);;
let source_prefix_motive_grading_theorems=["SOURCE_READY_SELECTED_MOTIVE_GRADE",SOURCE_READY_SELECTED_MOTIVE_GRADE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PREFIX MOTIVE GRADING VERIFIED] %s\n%!" name)source_prefix_motive_grading_theorems;;
