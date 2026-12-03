(* Actual rule lookup and checked singleton minor classification select the
   same prefix value used by the concrete generated semantic step. *)
open Con_leche;;
open Source_generated_minor_exact;;
open Source_minor_selection;;
open Source_generation_ready;;
let SOURCE_RULE_MINOR_VALUE = prove
 (`!S g rd k j found s ihs prefix.
   source_generationReady g /\ source_genSlots g=source_readSlots rd /\
   source_classMinorSlot rd(source_callClass rd k)(cv_name(source_ctorVal(source_callCtor g rd k j)))=INR(s,ihs) /\
   source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=source_callClass rd k /\
     ctor=cv_name(source_ctorVal(source_callCtor g rd k j)) | _ -> F)
    (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found /\
   LENGTH(prefix:V list)=LENGTH(source_genPrefix g) ==>
   EL(source_genNumParams g+FST found)prefix=source_generatedMinorValue S g rd prefix k j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_callClass rd k`;`source_callCtor g rd k j`;`found:num#source_class_slot`]
    SOURCE_SELECTED_MINOR_SLOT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `meta:(num#num)list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_nthOption(source_readSlots rd)(FST(found:num#source_class_slot))=
    SOME(SourceMinor(source_callClass rd k)(cv_name(source_ctorVal(source_callCtor g rd k j)))meta)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_GET_DEFAULT;SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `FST(found:num#source_class_slot)=s` ASSUME_TAC THENL
   [MP_TAC(SPECL[`rd:source_class_read`;`source_callClass rd k`;`cv_name(source_ctorVal(source_callCtor g rd k j))`;
      `s:num`;`ihs:(num#num)list`;`FST(found:num#source_class_slot)`;`meta:(num#num)list`]SOURCE_CLASS_MINOR_SLOT_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`k:num`;`j:num`;`s:num`;`ihs:(num#num)list`]
    SOURCE_GENERATED_MINOR_EXACT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC SOURCE_GENERATED_MINOR_VALUE_SELECTED THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `LENGTH(prefix:V list)=LENGTH(source_genPrefix g)` THEN
  SUBGOAL_THEN `LENGTH(source_genPrefix g)=source_genNumParams g+LENGTH(source_genSlots g)` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_GENERATION_READY;SOURCE_PREFIX_BINDERS_LENGTH];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN ASM_MESON_TAC[]]);;
let SOURCE_CLASS_RULE_MINOR_VALUE = prove
 (`!S r env p tys rd ms k j ca g found prefix.
   source_classCtorOf r env p tys rd ms(source_callClass rd k)ca=INR(source_callCtor g rd k j) /\
   source_generationReady g /\ source_genSlots g=source_readSlots rd /\
   source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=source_callClass rd k /\
     ctor=cv_name(source_ctorVal(source_callCtor g rd k j)) | _ -> F)
    (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found /\
   LENGTH(prefix:V list)=LENGTH(source_genPrefix g) ==>
   EL(source_genNumParams g+FST found)prefix=source_generatedMinorValue S g rd prefix k j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
    `ms:source_target_major list`;`source_callClass rd k`;`ca:constant_val#num`;`source_callCtor g rd k j`]SOURCE_CLASS_CTOR_MINOR_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `s:num`(X_CHOOSE_THEN `ihs:(num#num)list` ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_ctorVal(source_callCtor g rd k j)=FST(ca:constant_val#num)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_CTOR_FIELDS];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_RULE_MINOR_VALUE THEN MAP_EVERY EXISTS_TAC[`s:num`;`ihs:(num#num)list`] THEN ASM_REWRITE_TAC[]);;
let source_rule_minor_value_theorems=["SOURCE_RULE_MINOR_VALUE",SOURCE_RULE_MINOR_VALUE;"SOURCE_CLASS_RULE_MINOR_VALUE",SOURCE_CLASS_RULE_MINOR_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RULE MINOR VALUE VERIFIED] %s\n%!" name)source_rule_minor_value_theorems;;
