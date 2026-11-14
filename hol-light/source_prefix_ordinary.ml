(* The value supplied at an actual ordinary minor slot belongs to the same
   generated type at the full recursor prefix depth. *)
open Con_leche;;
open Source_prefix_weakening;;
open Source_ordinary_depth;;
let SOURCE_ORDINARY_MINOR_LATER = prove
 (`!g c x d ty later. ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\ source_minorTy g c x d=SOME ty /\ d<=later /\
   source_fvarRange ty<=d /\ source_fvarRange(source_ctorDeclared x)<=d /\ source_fvarRange(source_ctorWalked x)<=d /\
   source_fvarRange(source_motVar g c)<=d /\
   ALL(\a. source_fvarRange a<=d)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   source_minorTy g c x later=SOME ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[LE_EXISTS](ASSUME `d<=later`)) THEN DISCH_THEN(X_CHOOSE_THEN `extra:num` ASSUME_TAC) THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`d:num`;`ty:kexpr`]SOURCE_ORDINARY_MINOR_DEPTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `extra:num`) THEN ASM_REWRITE_TAC[]);;
let SOURCE_PREFIX_ORDINARY_MINOR = prove
 (`!g pre s c ctor ihs x S cval env phi rho xs.
   source_prefixBinders g=SOME pre /\ s<LENGTH(source_genSlots g) /\
   LENGTH(source_genParams g)=source_genNumParams g /\
   source_getDefault(source_genSlots g)s source_defaultSlot=SourceMinor c ctor ihs /\
   source_find(\x. cv_name(source_ctorVal x)=ctor)(source_getDefault(source_genCtors g)c [])=SOME x /\
   source_rawFieldFrames 0 pre /\ source_spineFit S cval env phi rho(source_readFields 0 pre)xs /\
   ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\
   source_fvarRange(source_ctorDeclared x)<=source_genNumParams g+s /\
   source_fvarRange(source_ctorWalked x)<=source_genNumParams g+s /\
   source_fvarRange(source_motVar g c)<=source_genNumParams g+s /\
   ALL(\a. source_fvarRange a<=source_genNumParams g+s)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   ?ty. source_minorTy g c x(LENGTH pre)=SOME ty /\
    st_mem S(EL(source_genNumParams g+s)xs)(interp S cval env(source_readAt(LENGTH pre)ty)phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`;`s:num`;`c:num`;`ctor:kname`;`ihs:(num#num)list`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]SOURCE_FULL_PREFIX_MINOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `found:source_class_ctor`(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `found:source_class_ctor=x` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  EXISTS_TAC `ty:kexpr` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_ORDINARY_MINOR_LATER THEN EXISTS_TAC `source_genNumParams g+s` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`]SOURCE_PREFIX_BINDERS_LENGTH) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LE_ADD_LCANCEL] THEN ASM_MESON_TAC[LT_IMP_LE];
    ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE]]);;
let source_prefix_ordinary_theorems=[
 "SOURCE_ORDINARY_MINOR_LATER",SOURCE_ORDINARY_MINOR_LATER;
 "SOURCE_PREFIX_ORDINARY_MINOR",SOURCE_PREFIX_ORDINARY_MINOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PREFIX ORDINARY VERIFIED] %s\n%!" name)source_prefix_ordinary_theorems;;
