(* Actual constructor classification selects the actual generator minor and
   supplies recursive motive scopes; successful rule generation then gives
   the complete syntactic readiness of every recursive call row. *)
open Con_leche;;
open Source_generated_minor_exact;;
open Source_ctor_recursive_motives;;
open Source_generated_call_ready;;
open Source_generation_ready;;
let SOURCE_GENERATED_CTOR_RECURSIVE_MOTIVES = prove
 (`!r env p tys rd ms c j ca x g.
   source_classCtorOf r env p tys rd ms(source_callClass rd c)ca=INR x /\
   source_callCtor g rd c j=x /\ source_genSlots g=source_readSlots rd /\
   source_recursiveSlotsOrdered 0(source_genSlots g) ==>
   source_generatedMinorFind g rd c j=SOME(source_generatedMinorSlot g rd c j) /\
   ALL(\q. source_fvarRange(source_motVar g(FST(SND q)))<=
     source_genNumParams g+source_generatedMinorSlot g rd c j)(source_ihRows x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
    `ms:source_target_major list`;`source_callClass rd c`;`ca:constant_val#num`;`x:source_class_ctor`]SOURCE_CLASS_CTOR_MINOR_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `s:num`(X_CHOOSE_THEN `ihs:(num#num)list` ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_ctorVal x=FST(ca:constant_val#num)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_CTOR_FIELDS];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`c:num`;`j:num`;`s:num`;`ihs:(num#num)list`]
    SOURCE_GENERATED_MINOR_EXACT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CLASS_CTOR_RECURSIVE_MOTIVES THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
    `ms:source_target_major list`;`source_callClass rd c`;`ca:constant_val#num`;`ihs:(num#num)list`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_GENERATED_CTOR_CALL_ROWS_READY = prove
 (`!r env p tys rd ms c j ca x g recOf us rhs.
   source_classCtorOf r env p tys rd ms(source_callClass rd c)ca=INR x /\
   source_callCtor g rd c j=x /\ source_genSlots g=source_readSlots rd /\
   source_recursiveSlotsOrdered 0(source_genSlots g) /\ source_generationReady g /\
   MEM x(source_getDefault(source_genCtors g)(source_callClass rd c)[]) /\
   source_classGenRule g recOf us(source_callClass rd c)x=SOME rhs ==>
   ?fvs rest ws.
    source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
    source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
    !l. l<LENGTH(source_ihRows x) ==> source_callRowReady g x fvs ws l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
    `ms:source_target_major list`;`c:num`;`j:num`;`ca:constant_val#num`;`x:source_class_ctor`;`g:source_class_gen`]
    SOURCE_GENERATED_CTOR_RECURSIVE_MOTIVES) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_generatedMinorSlot g rd c j<LENGTH(source_genSlots g)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_GENERATED_MINOR_SELECTED];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_genPrefix g)=source_genNumParams g+LENGTH(source_genSlots g)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_GENERATION_READY;SOURCE_PREFIX_BINDERS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`recOf:num->kname option`;`us:klevel list`;`source_callClass rd c`;
    `x:source_class_ctor`;`rhs:kexpr`]SOURCE_GENERATED_CALL_ROWS_READY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`source_callClass rd c`;`x:source_class_ctor`;`LENGTH(source_genSlots g)`]
     SOURCE_READY_CTOR_RANGES) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ASM_MESON_TAC[SOURCE_GENERATION_READY;SOURCE_GENERATION_CLOSED];
    REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `q:num#num#num` THEN DISCH_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `source_genNumParams g+source_generatedMinorSlot g rd c j` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[ALL_MEM];
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `source_genNumParams g+LENGTH(source_genSlots g)` THEN
      ASM_SIMP_TAC[LE_ADD;LE_ADD_LCANCEL;LT_IMP_LE]]]);;
let source_generated_recursive_ready_theorems=[
 "SOURCE_GENERATED_CTOR_RECURSIVE_MOTIVES",SOURCE_GENERATED_CTOR_RECURSIVE_MOTIVES;
 "SOURCE_GENERATED_CTOR_CALL_ROWS_READY",SOURCE_GENERATED_CTOR_CALL_ROWS_READY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED RECURSIVE READY VERIFIED] %s\n%!" name)source_generated_recursive_ready_theorems;;
