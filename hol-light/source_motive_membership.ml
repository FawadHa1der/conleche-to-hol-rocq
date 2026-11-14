(* Extract the actual prefix motive binder and its dependent membership;
   transport its unchanged type to the full generated rule prefix. *)
open Con_leche;;
open Source_prefix_weakening;;
open Source_motive_depth;;
let SOURCE_PREFIX_MOTIVE_ENTRY = prove
 (`!g pre s key c. source_prefixBinders g=SOME pre /\ s<LENGTH(source_genSlots g) /\
   source_getDefault(source_genSlots g)s source_defaultSlot=SourceMotive key /\
   c=LENGTH(FILTER(\s'. source_isMotive(source_getDefault(source_genSlots g)s' source_defaultSlot))(list_of_seq(\i. i)s)) ==>
   source_motiveTy g c(source_genNumParams g+s)=SOME(EL(LENGTH(source_genParams g)+s)pre)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`;`s:num`]SOURCE_PREFIX_BINDER_ENTRY) THEN
  ASM_REWRITE_TAC[SOURCE_PREFIX_SLOT_TYPE;LET_DEF;LET_END_DEF]);;
let SOURCE_FULL_PREFIX_MOTIVE = prove
 (`!g pre s key c S cval env phi rho xs.
   source_prefixBinders g=SOME pre /\ s<LENGTH(source_genSlots g) /\ LENGTH(source_genParams g)=source_genNumParams g /\
   source_getDefault(source_genSlots g)s source_defaultSlot=SourceMotive key /\
   c=LENGTH(FILTER(\s'. source_isMotive(source_getDefault(source_genSlots g)s' source_defaultSlot))(list_of_seq(\i. i)s)) /\
   source_rawFieldFrames 0 pre /\ source_spineFit S cval env phi rho(source_readFields 0 pre)xs ==>
   ?ty. source_motiveTy g c(source_genNumParams g+s)=SOME ty /\ source_frame(source_genNumParams g+s)ty /\
    st_mem S(EL(source_genNumParams g+s)xs)(interp S cval env(source_readAt(LENGTH pre)ty)phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `EL(source_genNumParams g+s)(pre:kexpr list)` THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`;`s:num`;`key:source_class_key`;`c:num`]SOURCE_PREFIX_MOTIVE_ENTRY) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_FULL_PREFIX_ENTRY THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`]SOURCE_PREFIX_BINDERS_LENGTH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL]);;
let SOURCE_PREFIX_MOTIVE_AT_RULE = prove
 (`!g pre s key c S cval env phi rho xs.
   source_prefixBinders g=SOME pre /\ s<LENGTH(source_genSlots g) /\ LENGTH(source_genParams g)=source_genNumParams g /\
   source_getDefault(source_genSlots g)s source_defaultSlot=SourceMotive key /\
   c=LENGTH(FILTER(\s'. source_isMotive(source_getDefault(source_genSlots g)s' source_defaultSlot))(list_of_seq(\i. i)s)) /\
   source_rawFieldFrames 0 pre /\ source_spineFit S cval env phi rho(source_readFields 0 pre)xs /\
   source_fvarRange(source_getDefault(source_genFormerTys g)c(EBVar 0))<=source_genNumParams g+s /\
   ALL(\a. source_fvarRange a<=source_genNumParams g+s)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   ?ty. source_motiveTy g c(LENGTH pre)=SOME ty /\
    st_mem S(EL(source_genNumParams g+s)xs)(interp S cval env(source_readAt(LENGTH pre)ty)phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`;`s:num`;`key:source_class_key`;`c:num`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]SOURCE_FULL_PREFIX_MOTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC) THEN EXISTS_TAC `ty:kexpr` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_genNumParams g+s<=LENGTH(pre:kexpr list)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`]SOURCE_PREFIX_BINDERS_LENGTH) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LE_ADD_LCANCEL] THEN ASM_MESON_TAC[LT_IMP_LE];ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[LE_EXISTS](ASSUME `source_genNumParams g+s<=LENGTH(pre:kexpr list)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `extra:num` ASSUME_TAC) THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`source_genNumParams g+s`;`ty:kexpr`]SOURCE_MOTIVE_DEPTH) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE];DISCH_THEN(MP_TAC o SPEC `extra:num`) THEN ASM_REWRITE_TAC[]]);;
let source_motive_membership_theorems=[
 "SOURCE_PREFIX_MOTIVE_ENTRY",SOURCE_PREFIX_MOTIVE_ENTRY;
 "SOURCE_FULL_PREFIX_MOTIVE",SOURCE_FULL_PREFIX_MOTIVE;
 "SOURCE_PREFIX_MOTIVE_AT_RULE",SOURCE_PREFIX_MOTIVE_AT_RULE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE MOTIVE MEMBERSHIP VERIFIED] %s\n%!" name)source_motive_membership_theorems;;
