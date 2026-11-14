(* Minor selection uses functional constructor keys derived by the accepted
   source pipeline, allowing duplicate stored metadata names. *)
open Con_leche;;
open Source_ready_minor_reading;;
open Source_accepted_generator_identity;;
let SOURCE_READY_FUNCTIONAL_MINOR_READING = prove
 (`!g c x found S cval env phi rho values.
   source_generationReady g /\
   source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
    (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found /\
   source_keyFunctional(\x. cv_name(source_ctorVal x))(source_getDefault(source_genCtors g)c []) /\
   MEM x(source_getDefault(source_genCtors g)c []) /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))values /\
   ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) ==>
   ?ty. source_minorTy g c x(LENGTH(source_genPrefix g))=SOME ty /\
    st_mem S(EL(source_genNumParams g+FST found)values)
      (interp S cval env(source_readAt(LENGTH(source_genPrefix g))ty)phi(source_consValues values rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`found:num#source_class_slot`]SOURCE_SELECTED_MINOR_SLOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ihs:(num#num)list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_find(\y. cv_name(source_ctorVal y)=cv_name(source_ctorVal x))(source_getDefault(source_genCtors g)c [])=SOME x` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_KEY_FUNCTIONAL_FIND THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(source_ctorDeclared x)<=source_genNumParams g+FST(found:num#source_class_slot) /\
    source_fvarRange(source_ctorWalked x)<=source_genNumParams g+FST found` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_READY_CTOR_RANGES THEN EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\e. source_fvarRange e<=source_genNumParams g+FST(found:num#source_class_slot))
    (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_READY_MAJOR_RANGES THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(source_motVar g c)<=source_genNumParams g+FST(found:num#source_class_slot)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_READY_MINOR_MOTIVE_RANGE THEN MAP_EVERY EXISTS_TAC[`cv_name(source_ctorVal x)`;`ihs:(num#num)list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_genPrefix g`;`FST(found:num#source_class_slot)`;`c:num`;
    `cv_name(source_ctorVal x)`;`ihs:(num#num)list`;`x:source_class_ctor`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`rho:num->V`;`values:V list`]SOURCE_PREFIX_ORDINARY_MINOR_READING) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_GENERATION_READY]) THEN ASM_REWRITE_TAC[]);;
let SOURCE_READY_FUNCTIONAL_RULE_READING = prove
 (`!g recOf us c x rhs S cval env phi rho values.
   source_generationReady g /\ ALL(source_keyFunctional(\x. cv_name(source_ctorVal x)))(source_genCtors g) /\
   source_classGenRule g recOf us c x=SOME rhs /\ MEM x(source_getDefault(source_genCtors g)c []) /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))values /\
   ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) ==>
   ?found ty.
    source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
     (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found /\
    source_minorTy g c x(LENGTH(source_genPrefix g))=SOME ty /\
    st_mem S(EL(source_genNumParams g+FST found)values)
      (interp S cval env(source_readAt(LENGTH(source_genPrefix g))ty)phi(source_consValues values rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_keyFunctional(\x. cv_name(source_ctorVal x))(source_getDefault(source_genCtors g)c [])` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_GET_DEFAULT] THEN COND_CASES_TAC THENL
     [ASM_MESON_TAC[ALL_EL];REWRITE_TAC[SOURCE_KEY_FUNCTIONAL_EMPTY]];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`recOf:num->kname option`;`us:klevel list`;`c:num`;`x:source_class_ctor`;`rhs:kexpr`]
    SOURCE_GENERATED_RULE_SELECTED) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `found:num#source_class_slot` ASSUME_TAC) THEN
  EXISTS_TAC `found:num#source_class_slot` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_READY_FUNCTIONAL_MINOR_READING THEN ASM_REWRITE_TAC[]);;
let source_functional_minor_reading_theorems=[
 "SOURCE_READY_FUNCTIONAL_MINOR_READING",SOURCE_READY_FUNCTIONAL_MINOR_READING;
 "SOURCE_READY_FUNCTIONAL_RULE_READING",SOURCE_READY_FUNCTIONAL_RULE_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FUNCTIONAL MINOR READING VERIFIED] %s\n%!" name)source_functional_minor_reading_theorems;;
