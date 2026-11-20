(* The actual prefix minor entry is graded at the full fitting prefix,
   including recursive IH domains. Only the checked prefix grading is used. *)
open Con_leche;;
open Source_prefix_type_grading;;
open Source_prefix_recursive_minor;;
let SOURCE_PREFIX_RECURSIVE_MINOR_GRADE = prove
 (`!g pre s c ctor ihs x S cval env phi rho xs.
   source_prefixBinders g=SOME pre /\ s<LENGTH(source_genSlots g) /\
   LENGTH(source_genParams g)=source_genNumParams g /\
   source_getDefault(source_genSlots g)s source_defaultSlot=SourceMinor c ctor ihs /\
   source_find(\x. cv_name(source_ctorVal x)=ctor)(source_getDefault(source_genCtors g)c [])=SOME x /\
   source_rawFieldFrames 0(MAP source_eraseFVarTys pre) /\
   source_goodFields S cval env phi rho(source_readFields 0 pre) /\
   source_spineFit S cval env phi rho(source_readFields 0 pre)xs /\
   ALL(\row. source_fvarRange(source_motVar g(FST(SND row)))<=source_genNumParams g+s)(source_ihRows x) /\
   source_fvarRange(source_ctorDeclared x)<=source_genNumParams g+s /\
   source_fvarRange(source_ctorWalked x)<=source_genNumParams g+s /\
   source_fvarRange(source_motVar g c)<=source_genNumParams g+s /\
   ALL(\a. source_fvarRange a<=source_genNumParams g+s)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   ?ty. source_minorTy g c x(LENGTH pre)=SOME ty /\
    source_gradedTy S cval env phi(source_consValues xs rho)(source_readAt(LENGTH pre)ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`;`s:num`;`c:num`;`ctor:kname`;`ihs:(num#num)list`]SOURCE_PREFIX_MINOR_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `found:source_class_ctor` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `found:source_class_ctor=x` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `source_genNumParams g+s<LENGTH(pre:kexpr list)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`]SOURCE_PREFIX_BINDERS_LENGTH) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL];ALL_TAC] THEN
  MP_TAC(SPECL[`pre:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`xs:V list`;`source_genNumParams g+s`]SOURCE_FULL_PREFIX_READING_ENTRY) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `EL(source_genNumParams g+s)(pre:kexpr list)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_GENERATED_MINOR_LATER THEN EXISTS_TAC `source_genNumParams g+s` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LT_IMP_LE];
    MATCH_MP_TAC SOURCE_FULL_PREFIX_TYPE_GRADED THEN ASM_REWRITE_TAC[]]);;
let source_prefix_recursive_grading_theorems=["SOURCE_PREFIX_RECURSIVE_MINOR_GRADE",SOURCE_PREFIX_RECURSIVE_MINOR_GRADE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PREFIX RECURSIVE GRADING VERIFIED] %s\n%!" name)source_prefix_recursive_grading_theorems;;
