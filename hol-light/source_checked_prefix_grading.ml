(* The checked whole generated recursor grades its actual prefix telescope. *)
open Con_leche;;
open Source_recursor_major_grading;;
let SOURCE_GOOD_FIELDS_INITIAL = prove
 (`!fs S cval env phi rho gs. source_goodFields S cval env phi rho(APPEND fs gs) ==>
   source_goodFields S cval env phi rho fs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND;SOURCE_GOOD_FIELDS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_READY_RECURSOR_PREFIX_GRADED = prove
 (`!g c slot fvs major ty S cval env phi rho.
   source_generationReady g /\ source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\ source_classGenRecTy g c=SOME ty /\
   GradedDenoted S cval env(source_readAt 0 ty)phi rho ==>
   source_goodFields S cval env phi rho(source_readFields 0(source_genPrefix g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`slot:num`;`fvs:kexpr list`;`major:kexpr`;`ty:kexpr`]
    SOURCE_READY_RECURSOR_READING) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_goodFields S cval env phi rho(source_recursorFields g fvs major)` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_TELESCOPE_FIELDS THEN EXISTS_TAC `source_recursorResult g c fvs major` THEN ASM_MESON_TAC[];
    REWRITE_TAC[SOURCE_RECURSOR_FIELDS;SOURCE_READ_FIELDS_APPEND;ADD_CLAUSES] THEN
    MESON_TAC[SOURCE_GOOD_FIELDS_INITIAL]]);;
let source_checked_prefix_grading_theorems=[
 "SOURCE_GOOD_FIELDS_INITIAL",SOURCE_GOOD_FIELDS_INITIAL;
 "SOURCE_READY_RECURSOR_PREFIX_GRADED",SOURCE_READY_RECURSOR_PREFIX_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED PREFIX GRADING VERIFIED] %s\n%!" name)source_checked_prefix_grading_theorems;;
