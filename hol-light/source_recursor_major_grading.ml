(* Grading of the checked whole generated recursor type supplies grading
   of the final major domain at every actually fitting input prefix. *)
open Con_leche;;
open Source_telescope_context;;
open Source_recursor_value;;
open Source_recursor_input_fit;;
let SOURCE_GOOD_FIELDS_FITTING_TAIL = prove
 (`!fs S cval env phi rho gs xs.
   source_goodFields S cval env phi rho(APPEND fs gs) /\
   source_spineFit S cval env phi rho fs xs ==>
   source_goodFields S cval env phi(source_consValues xs rho)gs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[APPEND;SOURCE_SPINE_FIT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_CONS_VALUES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;APPEND;SOURCE_GOOD_FIELDS;SOURCE_CONS_VALUES] THEN
  ASM_MESON_TAC[]);;
let SOURCE_RECURSOR_MAJOR_GRADED = prove
 (`!g fvs major S cval env phi rho prefix indices body.
   GradedDenoted S cval env(source_mkPis(source_recursorFields g fvs major)body)phi rho /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_spineFit S cval env phi(source_consValues prefix rho)
    (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices ==>
   source_gradedTy S cval env phi(source_consValues indices(source_consValues prefix rho))
    (source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_goodFields S cval env phi rho(source_recursorFields g fvs major)` MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_GRADED_TELESCOPE_FIELDS];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RECURSOR_FIELDS;SOURCE_READ_FIELDS_APPEND;SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP;
    ADD_CLAUSES;SOURCE_READ_FIELDS] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`source_readFields 0(source_genPrefix g)`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`rho:num->V`;
    `APPEND(source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))
      [source_readAt(LENGTH(source_genPrefix g)+LENGTH(fvs:kexpr list))major]`;`prefix:V list`]SOURCE_GOOD_FIELDS_FITTING_TAIL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs)`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues prefix rho`;
    `[source_readAt(LENGTH(source_genPrefix g)+LENGTH(fvs:kexpr list))major]`;`indices:V list`]SOURCE_GOOD_FIELDS_FITTING_TAIL) THEN
  ASM_REWRITE_TAC[SOURCE_GOOD_FIELDS]);;
let SOURCE_READY_RECURSOR_MAJOR_GRADED = prove
 (`!g c slot fvs major ty S cval env phi rho prefix indices.
   source_generationReady g /\ source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\ source_classGenRecTy g c=SOME ty /\
   GradedDenoted S cval env(source_readAt 0 ty)phi rho /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_spineFit S cval env phi(source_consValues prefix rho)
    (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices ==>
   source_gradedTy S cval env phi(source_consValues indices(source_consValues prefix rho))
    (source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`slot:num`;`fvs:kexpr list`;`major:kexpr`;`ty:kexpr`]
    SOURCE_READY_RECURSOR_READING) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_RECURSOR_MAJOR_GRADED THEN EXISTS_TAC `source_recursorResult g c fvs major` THEN
  ASM_MESON_TAC[]);;
let source_recursor_major_grading_theorems=[
 "SOURCE_GOOD_FIELDS_FITTING_TAIL",SOURCE_GOOD_FIELDS_FITTING_TAIL;
 "SOURCE_RECURSOR_MAJOR_GRADED",SOURCE_RECURSOR_MAJOR_GRADED;
 "SOURCE_READY_RECURSOR_MAJOR_GRADED",SOURCE_READY_RECURSOR_MAJOR_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSOR MAJOR GRADING VERIFIED] %s\n%!" name)source_recursor_major_grading_theorems;;
