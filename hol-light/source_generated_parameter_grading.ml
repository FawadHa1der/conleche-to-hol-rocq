(* Fitted generated input domains grade the concrete major parameters at
   the prefix valuation, before the supplied index values are pushed. *)
open Con_leche;;
open Source_recursor_major_grading;;
open Source_recursor_parameter_fit;;
open Source_reading_lift;;
let SOURCE_BOUNDS_LIFT_DENOTED = prove
 (`!d e xs S cval env phi rho. source_fvarRange e<=d /\ source_bvarBound e=0 ==>
   (GradedDenoted S cval env(source_readAt(d+LENGTH xs)e)phi(source_consValues xs rho) <=>
    GradedDenoted S cval env(source_readAt d e)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSE_ADD;LE_0;GRADED_LIFTN;SOURCE_SHIFT_CONS_VALUES]);;
let SOURCE_GENERATED_PARAMETERS_GRADED = prove
 (`!g c d fvs major S cval env phi rho indices.
   source_generationReady g /\ d=LENGTH(source_genPrefix g) /\
   source_genMajor g c d=SOME(fvs,major) /\ LENGTH(indices:V list)=LENGTH(fvs:kexpr list) /\
   GradedDenoted S cval env(source_readAt(d+LENGTH(fvs:kexpr list))major)phi(source_consValues indices rho) ==>
   ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)
    (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)
    (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_READY_CLASS_ARGUMENT_BOUNDS];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. GradedDenoted S cval env(source_readAt(d+LENGTH(fvs:kexpr list))a)phi(source_consValues indices rho))
    (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`APPEND(MAP(source_readAt(d+LENGTH(fvs:kexpr list)))(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))
      (MAP(source_readAt(d+LENGTH(fvs:kexpr list)))fvs)`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `source_consValues indices rho`;`EConst(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))
        (source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))`]GRADED_SPINE_INV) THEN
    MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`d:num`;`fvs:kexpr list`;`major:kexpr`]SOURCE_GENERATED_MAJOR_NAMED_READING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th->REWRITE_TAC[GSYM th]) THEN
    ASM_REWRITE_TAC[ALL_APPEND;ALL_MAP;o_DEF] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN
  MP_TAC(SPECL[`d:num`;`a:kexpr`;`indices:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`rho:num->V`]SOURCE_BOUNDS_LIFT_DENOTED) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ALL_MEM];ASM_MESON_TAC[ALL_MEM]]);;
let SOURCE_READY_RECURSOR_PARAMETERS_GRADED = prove
 (`!g c slot fvs major ty S cval env phi rho prefix indices.
   source_generationReady g /\ source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\ source_classGenRecTy g c=SOME ty /\
   GradedDenoted S cval env(source_readAt 0 ty)phi rho /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_spineFit S cval env phi(source_consValues prefix rho)
    (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices ==>
   ALL(\a. GradedDenoted S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))
    (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_READY_RECURSOR_MAJOR_GRADED)))SOURCE_READY_RECURSOR_MAJOR_GRADED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[SOURCE_GRADEDTY] THEN STRIP_TAC] THEN
  MATCH_MP_TAC SOURCE_GENERATED_PARAMETERS_GRADED THEN
  MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`major:kexpr`;`indices:V list`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs)`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues prefix rho`;`indices:V list`]
    SOURCE_SPINE_FIT_LENGTH) THEN ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP]);;
let source_generated_parameter_grading_theorems=[
 "SOURCE_BOUNDS_LIFT_DENOTED",SOURCE_BOUNDS_LIFT_DENOTED;
 "SOURCE_GENERATED_PARAMETERS_GRADED",SOURCE_GENERATED_PARAMETERS_GRADED;
 "SOURCE_READY_RECURSOR_PARAMETERS_GRADED",SOURCE_READY_RECURSOR_PARAMETERS_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED PARAMETER GRADING VERIFIED] %s\n%!" name)source_generated_parameter_grading_theorems;;
