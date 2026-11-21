(* The actual recursive minor is graded at the fitted complete prefix.
   Exact constructor keys suffice even when the class list repeats a key. *)
open Con_leche;;
open Source_generated_recursive_ready;;
open Source_ready_minor_reading;;
open Source_prefix_recursive_grading;;
let SOURCE_GENERATED_CTOR_MINOR_GRADE = prove
 (`!r env p tys rd ms c j ca x g S cval phi rho prefix.
   source_classCtorOf r env p tys rd ms(source_callClass rd c)ca=INR x /\
   source_callCtor g rd c j=x /\ source_genSlots g=source_readSlots rd /\
   source_recursiveSlotsOrdered 0(source_genSlots g) /\ source_generationReady g /\
   source_keyFunctional(\y. cv_name(source_ctorVal y))(source_getDefault(source_genCtors g)(source_callClass rd c)[]) /\
   MEM x(source_getDefault(source_genCtors g)(source_callClass rd c)[]) /\
   source_goodFields S cval env phi rho(source_readFields 0(source_genPrefix g)) /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix ==>
   ?ty. source_minorTy g(source_callClass rd c)x(LENGTH(source_genPrefix g))=SOME ty /\
    source_gradedTy S cval env phi(source_consValues prefix rho)(source_readAt(LENGTH(source_genPrefix g))ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
    `ms:source_target_major list`;`c:num`;`j:num`;`ca:constant_val#num`;`x:source_class_ctor`;`g:source_class_gen`]
    SOURCE_GENERATED_CTOR_RECURSIVE_MOTIVES) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`c:num`;`j:num`;`source_generatedMinorSlot g rd c j`]
    SOURCE_GENERATED_MINOR_SELECTED) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `meta:(num#num)list` ASSUME_TAC)) THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_genPrefix g`;`source_generatedMinorSlot g rd c j`;
    `source_callClass rd c`;`cv_name(source_ctorVal x)`;`meta:(num#num)list`;`x:source_class_ctor`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`]
    SOURCE_PREFIX_RECURSIVE_MINOR_GRADE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_GENERATION_READY];
      ASM_MESON_TAC[SOURCE_GENERATION_READY];
      MATCH_MP_TAC SOURCE_KEY_FUNCTIONAL_FIND THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[SOURCE_GENERATION_READY];
      ASM_MESON_TAC[SOURCE_READY_CTOR_RANGES];
      ASM_MESON_TAC[SOURCE_READY_CTOR_RANGES];
      MATCH_MP_TAC SOURCE_READY_MINOR_MOTIVE_RANGE THEN
      MAP_EVERY EXISTS_TAC[`cv_name(source_ctorVal x)`;`meta:(num#num)list`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_READY_MAJOR_RANGES THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[]]);;
let source_generated_minor_grade_theorems=["SOURCE_GENERATED_CTOR_MINOR_GRADE",SOURCE_GENERATED_CTOR_MINOR_GRADE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED MINOR GRADE VERIFIED] %s\n%!" name)source_generated_minor_grade_theorems;;
