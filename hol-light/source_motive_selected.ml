(* Recover the actual selected motive from the generated dependent prefix.
   Its class number is derived from the selector, not supplied separately. *)
open Con_leche;;
open Source_motive_rank;;
open Source_motive_membership;;
open Source_generated_arguments;;
let SOURCE_IS_MOTIVE_KEY = prove
 (`!slot. source_isMotive slot <=> ?key. slot=SourceMotive key`,
  MATCH_MP_TAC source_class_slot_INDUCT THEN REWRITE_TAC[SOURCE_IS_MOTIVE;distinctness "source_class_slot"] THEN MESON_TAC[]);;
let SOURCE_MOTIVE_SLOT_KEY = prove
 (`!rd c s. source_motiveSlot rd c=SOME s ==>
   ?key. source_getDefault(source_readSlots rd)s source_defaultSlot=SourceMotive key`,
  MESON_TAC[SOURCE_MOTIVE_SLOT_RANK;SOURCE_IS_MOTIVE_KEY]);;
let SOURCE_SELECTED_MOTIVE_VALUE = prove
 (`!g pre c s S cval env phi rho xs.
   source_prefixBinders g=SOME pre /\ LENGTH(source_genParams g)=source_genNumParams g /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_spineFit S cval env phi rho(source_readFields 0 pre)xs ==>
   interp S cval env(source_readAt(LENGTH pre)(source_motVar g c))phi(source_consValues xs rho)=
    EL(source_genNumParams g+s)xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(xs:V list)=LENGTH(pre:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_READ_FIELDS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `s<LENGTH(source_genSlots g)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`SourceClassRead(source_genSlots g)[]`;`c:num`;`s:num`]SOURCE_MOTIVE_SLOT_RANK) THEN ASM_REWRITE_TAC[SOURCE_READ_SLOTS] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_genNumParams g+s<LENGTH(xs:V list)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`]SOURCE_PREFIX_BINDERS_LENGTH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_MOT_VAR;SOURCE_SLOT_VAR] THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `LENGTH(xs:V list)=LENGTH(pre:kexpr list)`)] THEN
  MATCH_MP_TAC SOURCE_READ_VARIABLE_VALUE THEN ASM_REWRITE_TAC[]);;
let SOURCE_SELECTED_MOTIVE_TYPE = prove
 (`!g pre c s S cval env phi rho xs.
   source_prefixBinders g=SOME pre /\ LENGTH(source_genParams g)=source_genNumParams g /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_rawFieldFrames 0 pre /\ source_spineFit S cval env phi rho(source_readFields 0 pre)xs /\
   source_fvarRange(source_getDefault(source_genFormerTys g)c(EBVar 0))<=source_genNumParams g+s /\
   ALL(\a. source_fvarRange a<=source_genNumParams g+s)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   ?ty. source_motiveTy g c(LENGTH pre)=SOME ty /\
    st_mem S(interp S cval env(source_readAt(LENGTH pre)(source_motVar g c))phi(source_consValues xs rho))
     (interp S cval env(source_readAt(LENGTH pre)ty)phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?key. source_getDefault(source_genSlots g)s source_defaultSlot=SourceMotive key`
    (X_CHOOSE_THEN `key:source_class_key` ASSUME_TAC) THENL
   [MP_TAC(SPECL[`SourceClassRead(source_genSlots g)[]`;`c:num`;`s:num`]SOURCE_MOTIVE_SLOT_KEY) THEN ASM_REWRITE_TAC[SOURCE_READ_SLOTS];ALL_TAC] THEN
  MP_TAC(SPECL[`SourceClassRead(source_genSlots g)[]`;`c:num`;`s:num`]SOURCE_MOTIVE_SLOT_RANK) THEN ASM_REWRITE_TAC[SOURCE_READ_SLOTS] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`;`s:num`;`key:source_class_key`;`c:num`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]SOURCE_PREFIX_MOTIVE_AT_RULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC) THEN EXISTS_TAC `ty:kexpr` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`;`c:num`;`s:num`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]SOURCE_SELECTED_MOTIVE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;
let source_motive_selected_theorems=[
 "SOURCE_IS_MOTIVE_KEY",SOURCE_IS_MOTIVE_KEY;
 "SOURCE_MOTIVE_SLOT_KEY",SOURCE_MOTIVE_SLOT_KEY;
 "SOURCE_SELECTED_MOTIVE_VALUE",SOURCE_SELECTED_MOTIVE_VALUE;
 "SOURCE_SELECTED_MOTIVE_TYPE",SOURCE_SELECTED_MOTIVE_TYPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE MOTIVE SELECTED VERIFIED] %s\n%!" name)source_motive_selected_theorems;;
