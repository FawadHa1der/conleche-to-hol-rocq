(* The executed class constructor and rule select the concrete semantic
   minor; the lambda-list and selection witnesses are recovered internally. *)
open Con_leche;;
open Source_rule_minor_value;;
open Source_ready_named_rule_values;;
let SOURCE_CLASS_NAMED_RULE_VALUE = prove
 (`!S r metaEnv p tys rd ms k j ca g cval env phi rho recOf us rhs fvs rest ws prefix fields.
   SetTheory S /\ source_generationReady g /\ source_boundVariables(source_genParams g) /\
   source_classCtorOf r metaEnv p tys rd ms(source_callClass rd k)ca=INR(source_callCtor g rd k j) /\
   source_genSlots g=source_readSlots rd /\
   MEM(source_callCtor g rd k j)(source_getDefault(source_genCtors g)(source_callClass rd k)[]) /\
   source_openPisAtFvars(source_ctorNumFields(source_callCtor g rd k j))(source_ctorDeclared(source_callCtor g rd k j))
    (LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
   source_targetPiDomsWith fvs(source_ctorWalked(source_callCtor g rd k j))=SOME ws /\
   source_classGenRule g recOf us(source_callClass rd k)(source_callCtor g rd k j)=SOME rhs /\
   (!l. l<LENGTH(source_ihRows(source_callCtor g rd k j)) ==> source_callRowReady g(source_callCtor g rd k j)fvs ws l) /\
   source_spineFit S cval env phi rho(source_readFields 0(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)))
     (APPEND prefix fields) /\ LENGTH(prefix:V list)=LENGTH(source_genPrefix g) ==>
   spine_apps S(interp S cval env(source_readAt 0 rhs)phi rho)(APPEND prefix fields)=
   spine_apps S(source_generatedMinorValue S g rd prefix k j)
    (APPEND fields(MAP(\row. source_namedCallHypothesis S cval env phi rho prefix fields
      (source_callRow g rd(source_callCtor g rd k j)fvs ws row)(source_ruleCalleeName recOf(FST(SND row)))us)
      (source_ihRows(source_callCtor g rd k j))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_classGenRule g recOf us(source_callClass rd k)(source_callCtor g rd k j)=SOME rhs`) THEN
  REWRITE_TAC[SOURCE_RECURSIVE_RULE_RUN] THEN
  DISCH_THEN(X_CHOOSE_THEN `found:num#source_class_slot`(X_CHOOSE_THEN `fvs0:kexpr list`
    (X_CHOOSE_THEN `rest0:kexpr`(X_CHOOSE_THEN `ws0:kexpr list`(X_CHOOSE_THEN `ihs:kexpr list` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `(fvs0:kexpr list,rest0:kexpr)=(fvs,rest)` (fun th->MAP_EVERY SUBST_ALL_TAC(CONJUNCTS(REWRITE_RULE[PAIR_EQ]th))) THENL
   [POP_ASSUM_LIST(fun ths->MAP_EVERY ASSUME_TAC(List.filter(fun th->is_eq(concl th) &&
      (aconv(rhs(concl th)) `SOME(fvs0:kexpr list,rest0:kexpr)` || aconv(rhs(concl th)) `SOME(fvs:kexpr list,rest:kexpr)`))ths)) THEN
    ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `(ws0:kexpr list)=ws` SUBST_ALL_TAC THENL
   [POP_ASSUM_LIST(fun ths->MAP_EVERY ASSUME_TAC(List.filter(fun th->is_eq(concl th) &&
      (aconv(rhs(concl th)) `SOME(ws0:kexpr list)` || aconv(rhs(concl th)) `SOME(ws:kexpr list)`))ths)) THEN
    ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`source_callClass rd k`,`c:num`;`source_callCtor g rd k j`,`x:source_class_ctor`])
    (fst(strip_forall(concl SOURCE_READY_NAMED_RULE_VALUES))))SOURCE_READY_NAMED_RULE_VALUES) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `EL(source_genNumParams g+FST(found:num#source_class_slot))prefix=source_generatedMinorValue S g rd prefix k j`
    SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASS_RULE_MINOR_VALUE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`metaEnv:kenv`;`p:source_block_shape`;`tys:kexpr list`;
      `ms:source_target_major list`;`ca:constant_val#num`] THEN ASM_REWRITE_TAC[];
    REFL_TAC]);;
let source_class_named_rule_value_theorems=["SOURCE_CLASS_NAMED_RULE_VALUE",SOURCE_CLASS_NAMED_RULE_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS NAMED RULE VALUE VERIFIED] %s\n%!" name)source_class_named_rule_value_theorems;;
