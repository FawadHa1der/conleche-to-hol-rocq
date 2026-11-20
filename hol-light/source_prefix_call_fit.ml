(* Actual motive application typing forces the recursive call indices and
   major to fit at the shared prefix, even below fields and call arguments. *)
open Con_leche;;
open Source_prefix_motive_grading;;
open Source_motive_major_grading;;
open Source_ready_recursor_bounds;;
let SOURCE_PREFIX_MOTIVE_CALL_FIT = prove
 (`!g c s fvs major S cval env phi rho prefix extra indices value.
   SetTheory S /\ source_generationReady g /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   source_goodFields S cval env phi rho(source_readFields 0(source_genPrefix g)) /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   LENGTH indices=LENGTH fvs /\
   source_gradedTy S cval env phi(source_consValues extra(source_consValues prefix rho))
    (source_readAt(LENGTH(source_genPrefix g)+LENGTH extra)(mkAppN(source_motVar g c)(APPEND indices[value]))) ==>
   source_spineFit S cval env phi(source_consValues prefix rho)
    (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))
    (MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH extra)a)phi
      (source_consValues extra(source_consValues prefix rho)))indices) /\
   st_mem S(interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH extra)value)phi
     (source_consValues extra(source_consValues prefix rho)))
    (interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)major)phi
     (source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH extra)a)phi
      (source_consValues extra(source_consValues prefix rho)))indices)(source_consValues prefix rho))) /\
   source_gradedTy S cval env phi
    (source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH extra)a)phi
      (source_consValues extra(source_consValues prefix rho)))indices)(source_consValues prefix rho))
    (source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`s:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`rho:num->V`;`prefix:V list`]SOURCE_READY_SELECTED_MOTIVE_READING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`s:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`rho:num->V`;`prefix:V list`]SOURCE_READY_SELECTED_MOTIVE_GRADE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ty':kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ty':kexpr=ty` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`s:num`;`fvs:kexpr list`;`major:kexpr`]
    SOURCE_READY_SELECTED_MAJOR_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`s:num`]SOURCE_READY_SELECTED_MOTVAR_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`LENGTH(source_genPrefix g)`;`source_motVar g c`;`extra:V list`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues(prefix:V list)rho`]
    SOURCE_BOUNDS_LIFT_READ) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`LENGTH(source_genPrefix g)`;`fvs:kexpr list`;`major:kexpr`;`ty:kexpr`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues(prefix:V list)rho`;
    `source_consValues(extra:V list)(source_consValues prefix rho)`;
    `source_readAt(LENGTH(source_genPrefix g)+LENGTH(extra:V list))(source_motVar g c)`;
    `MAP(source_readAt(LENGTH(source_genPrefix g)+LENGTH(extra:V list)))(indices:kexpr list)`;
    `source_readAt(LENGTH(source_genPrefix g)+LENGTH(extra:V list))value`]SOURCE_GENERATED_MOTIVE_ARGUMENT_FIT) THEN
  ASM_REWRITE_TAC[LENGTH_MAP;GSYM MAP_o;o_DEF] THEN ANTS_TAC THENL
   [UNDISCH_TAC `source_gradedTy S cval env phi(source_consValues extra(source_consValues prefix rho))
     (source_readAt(LENGTH(source_genPrefix g)+LENGTH extra)(mkAppN(source_motVar g c)(APPEND indices[value])))` THEN
    REWRITE_TAC[SOURCE_READ_MKAPPN;MAP_APPEND;MAP];ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_GRADED_MOTIVE_MAJOR THEN
  MAP_EVERY EXISTS_TAC[`g:source_class_gen`;`c:num`;`ty:kexpr`] THEN ASM_REWRITE_TAC[]);;
let source_prefix_call_fit_theorems=["SOURCE_PREFIX_MOTIVE_CALL_FIT",SOURCE_PREFIX_MOTIVE_CALL_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PREFIX CALL FIT VERIFIED] %s\n%!" name)source_prefix_call_fit_theorems;;
