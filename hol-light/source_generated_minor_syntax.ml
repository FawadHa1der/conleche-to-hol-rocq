(* The actual generated rule and minor share their openings. Every IH row
   and the full argument telescope inherit scope from those executions. *)
open Con_leche;;
open Source_generated_recursive_ready;;
open Source_ready_ih_frames;;
let SOURCE_GENERATED_RECURSIVE_MINOR_SYNTAX = prove
 (`!r env p tys rd ms c j ca x g recOf us rhs ty.
   source_classCtorOf r env p tys rd ms(source_callClass rd c)ca=INR x /\
   source_callCtor g rd c j=x /\ source_genSlots g=source_readSlots rd /\
   source_recursiveSlotsOrdered 0(source_genSlots g) /\ source_generationReady g /\
   MEM x(source_getDefault(source_genCtors g)(source_callClass rd c)[]) /\
   source_classGenRule g recOf us(source_callClass rd c)x=SOME rhs /\
   source_minorTy g(source_callClass rd c)x(LENGTH(source_genPrefix g))=SOME ty ==>
   ?fvs res ws ihs.
    source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
    source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
    source_optionMapM(source_ihType g x(LENGTH(source_genPrefix g))fvs ws)
     (list_of_seq(\i. i)(LENGTH(source_ihRows x)))=SOME ihs /\
    (!l. l<LENGTH(source_ihRows x) ==> source_callRowReady g x fvs ws l) /\
    source_rawFieldFrames(LENGTH(source_genPrefix g))(MAP source_eraseFVarTys(APPEND(MAP source_fvarTypeD fvs)ihs)) /\
    source_fvarRange(source_ordinaryConclusion g(source_callClass rd c)x fvs res)<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
    source_bvarBound(source_ordinaryConclusion g(source_callClass rd c)x fvs res)=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_callClass rd c`;`x:source_class_ctor`;`LENGTH(source_genPrefix g)`;`ty:kexpr`]
    SOURCE_MINOR_TYPE_PARTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `res:kexpr`
    (X_CHOOSE_THEN `ws:kexpr list`(X_CHOOSE_THEN `ihs:kexpr list` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
    `ms:source_target_major list`;`c:num`;`j:num`;`ca:constant_val#num`;`x:source_class_ctor`;`g:source_class_gen`;
    `recOf:num->kname option`;`us:klevel list`;`rhs:kexpr`]SOURCE_GENERATED_CTOR_CALL_ROWS_READY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fvs':kexpr list`(X_CHOOSE_THEN `res':kexpr`(X_CHOOSE_THEN `ws':kexpr list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `fvs':kexpr list=fvs /\ res':kexpr=res /\ ws':kexpr list=ws` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "option";PAIR_EQ];ALL_TAC] THEN
  SUBGOAL_THEN `!l. l<LENGTH(source_ihRows x) ==> source_callRowReady g x fvs ws l` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(MATCH_MP (SPECL[`g:source_class_gen`;`recOf:num->kname option`;`us:klevel list`;`source_callClass rd c`;
    `x:source_class_ctor`;`rhs:kexpr`]SOURCE_GENERATED_RULE_SELECTED)
    (ASSUME `source_classGenRule g recOf us(source_callClass rd c)x=SOME rhs`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `found:num#source_class_slot` ASSUME_TAC) THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_ctorNumFields x` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`res:kexpr`;`ws:kexpr list`;`ihs:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_READY_RECURSIVE_FIELDS_FRAME THEN MAP_EVERY EXISTS_TAC[`source_callClass rd c`;`x:source_class_ctor`;`res:kexpr`;`ws:kexpr list`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL[`g:source_class_gen`;`source_callClass rd c`;`x:source_class_ctor`;`found:num#source_class_slot`;
      `fvs:kexpr list`;`res:kexpr`]SOURCE_READY_ORDINARY_CONCLUSION_BOUNDS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[ASSUME `LENGTH(fvs:kexpr list)=source_ctorNumFields x`]]]);;
let source_generated_minor_syntax_theorems=["SOURCE_GENERATED_RECURSIVE_MINOR_SYNTAX",SOURCE_GENERATED_RECURSIVE_MINOR_SYNTAX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED MINOR SYNTAX VERIFIED] %s\n%!" name)source_generated_minor_syntax_theorems;;
