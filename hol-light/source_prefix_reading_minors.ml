(* Exact minor membership uses the proved erased-prefix reading identity,
   retaining the original generated type and depth equation. *)
open Con_leche;;
open Source_prefix_read_bounds;;
open Source_prefix_ordinary;;
open Source_selected_minor;;
let SOURCE_FULL_PREFIX_MINOR_READING = prove
 (`!g pre s c ctor ihs S cval env phi rho xs.
   source_prefixBinders g=SOME pre /\ s<LENGTH(source_genSlots g) /\
   LENGTH(source_genParams g)=source_genNumParams g /\
   source_getDefault(source_genSlots g)s source_defaultSlot=SourceMinor c ctor ihs /\
   source_rawFieldFrames 0(MAP source_eraseFVarTys pre) /\ source_spineFit S cval env phi rho(source_readFields 0 pre)xs ==>
   ?x ty. source_find(\x. cv_name(source_ctorVal x)=ctor)(source_getDefault(source_genCtors g)c [])=SOME x /\
    source_minorTy g c x(source_genNumParams g+s)=SOME ty /\ source_fvarRange ty<=source_genNumParams g+s /\ source_bvarBound ty=0 /\
    st_mem S(EL(source_genNumParams g+s)xs)(interp S cval env(source_readAt(LENGTH pre)ty)phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`;`s:num`;`c:num`;`ctor:kname`;`ihs:(num#num)list`]SOURCE_PREFIX_MINOR_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x:source_class_ctor` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC[`x:source_class_ctor`;`EL(source_genNumParams g+s)(pre:kexpr list)`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FULL_PREFIX_READING_ENTRY THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`]SOURCE_PREFIX_BINDERS_LENGTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL]);;
let SOURCE_PREFIX_ORDINARY_MINOR_READING = prove
 (`!g pre s c ctor ihs x S cval env phi rho xs.
   source_prefixBinders g=SOME pre /\ s<LENGTH(source_genSlots g) /\
   LENGTH(source_genParams g)=source_genNumParams g /\
   source_getDefault(source_genSlots g)s source_defaultSlot=SourceMinor c ctor ihs /\
   source_find(\x. cv_name(source_ctorVal x)=ctor)(source_getDefault(source_genCtors g)c [])=SOME x /\
   source_rawFieldFrames 0(MAP source_eraseFVarTys pre) /\ source_spineFit S cval env phi rho(source_readFields 0 pre)xs /\
   ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\
   source_fvarRange(source_ctorDeclared x)<=source_genNumParams g+s /\
   source_fvarRange(source_ctorWalked x)<=source_genNumParams g+s /\
   source_fvarRange(source_motVar g c)<=source_genNumParams g+s /\
   ALL(\a. source_fvarRange a<=source_genNumParams g+s)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   ?ty. source_minorTy g c x(LENGTH pre)=SOME ty /\
    st_mem S(EL(source_genNumParams g+s)xs)(interp S cval env(source_readAt(LENGTH pre)ty)phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`;`s:num`;`c:num`;`ctor:kname`;`ihs:(num#num)list`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]SOURCE_FULL_PREFIX_MINOR_READING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `found:source_class_ctor`(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `found:source_class_ctor=x` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  EXISTS_TAC `ty:kexpr` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_ORDINARY_MINOR_LATER THEN EXISTS_TAC `source_genNumParams g+s` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`]SOURCE_PREFIX_BINDERS_LENGTH) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LE_ADD_LCANCEL] THEN ASM_MESON_TAC[LT_IMP_LE]);;
let SOURCE_SELECTED_ORDINARY_MINOR_READING = prove
 (`!g pre c x found S cval env phi rho values.
   source_prefixBinders g=SOME pre /\ LENGTH(source_genParams g)=source_genNumParams g /\
   source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
    (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found /\
   source_nameNodup(MAP(\x. cv_name(source_ctorVal x))(source_getDefault(source_genCtors g)c [])) /\
   MEM x(source_getDefault(source_genCtors g)c []) /\
   source_rawFieldFrames 0(MAP source_eraseFVarTys pre) /\ source_spineFit S cval env phi rho(source_readFields 0 pre)values /\
   ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\
   source_fvarRange(source_ctorDeclared x)<=source_genNumParams g+FST found /\
   source_fvarRange(source_ctorWalked x)<=source_genNumParams g+FST found /\
   source_fvarRange(source_motVar g c)<=source_genNumParams g+FST found /\
   ALL(\a. source_fvarRange a<=source_genNumParams g+FST found)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   ?ty. source_minorTy g c x(LENGTH pre)=SOME ty /\
    st_mem S(EL(source_genNumParams g+FST found)values)
      (interp S cval env(source_readAt(LENGTH pre)ty)phi(source_consValues values rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`found:num#source_class_slot`]SOURCE_SELECTED_MINOR_SLOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ihs:(num#num)list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_find(\y. cv_name(source_ctorVal y)=cv_name(source_ctorVal x))(source_getDefault(source_genCtors g)c [])=SOME x` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GENERATED_CTOR_FIND THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`;`FST(found:num#source_class_slot)`;`c:num`;`cv_name(source_ctorVal x)`;
    `ihs:(num#num)list`;`x:source_class_ctor`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`rho:num->V`;`values:V list`]SOURCE_PREFIX_ORDINARY_MINOR_READING) THEN ASM_REWRITE_TAC[]);;
let source_prefix_reading_minors_theorems=[
 "SOURCE_FULL_PREFIX_MINOR_READING",SOURCE_FULL_PREFIX_MINOR_READING;
 "SOURCE_PREFIX_ORDINARY_MINOR_READING",SOURCE_PREFIX_ORDINARY_MINOR_READING;
 "SOURCE_SELECTED_ORDINARY_MINOR_READING",SOURCE_SELECTED_ORDINARY_MINOR_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PREFIX READING MINORS VERIFIED] %s\n%!" name)source_prefix_reading_minors_theorems;;
