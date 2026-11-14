(* Actual selected motive membership from bounds of the original prefix
   readings. Variable annotations are related by exact reader equality. *)
open Con_leche;;
open Source_prefix_read_bounds;;
open Source_motive_selected;;
let SOURCE_READ_PREFIX_MOTIVE_ENTRY = prove
 (`!g pre c s S cval env phi rho xs.
   source_prefixBinders g=SOME pre /\ LENGTH(source_genParams g)=source_genNumParams g /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_rawFieldFrames 0(MAP source_eraseFVarTys pre) /\ source_spineFit S cval env phi rho(source_readFields 0 pre)xs ==>
   ?ty. source_motiveTy g c(source_genNumParams g+s)=SOME ty /\
    source_fvarRange ty<=source_genNumParams g+s /\ source_bvarBound ty=0 /\
    st_mem S(EL(source_genNumParams g+s)xs)(interp S cval env(source_readAt(LENGTH pre)ty)phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`SourceClassRead(source_genSlots g)[]`;`c:num`;`s:num`]SOURCE_MOTIVE_SLOT_RANK) THEN
  ASM_REWRITE_TAC[SOURCE_READ_SLOTS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?key. source_getDefault(source_genSlots g)s source_defaultSlot=SourceMotive key`
   (X_CHOOSE_THEN `key:source_class_key` ASSUME_TAC) THENL
   [MP_TAC(SPECL[`SourceClassRead(source_genSlots g)[]`;`c:num`;`s:num`]SOURCE_MOTIVE_SLOT_KEY) THEN ASM_REWRITE_TAC[SOURCE_READ_SLOTS];ALL_TAC] THEN
  EXISTS_TAC `EL(source_genNumParams g+s)(pre:kexpr list)` THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`;`s:num`;`key:source_class_key`;`c:num`]SOURCE_PREFIX_MOTIVE_ENTRY) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_FULL_PREFIX_READING_ENTRY THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`]SOURCE_PREFIX_BINDERS_LENGTH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL]);;
let SOURCE_READ_SELECTED_MOTIVE_TYPE = prove
 (`!g pre c s S cval env phi rho xs.
   source_prefixBinders g=SOME pre /\ LENGTH(source_genParams g)=source_genNumParams g /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_rawFieldFrames 0(MAP source_eraseFVarTys pre) /\ source_spineFit S cval env phi rho(source_readFields 0 pre)xs /\
   source_fvarRange(source_getDefault(source_genFormerTys g)c(EBVar 0))<=source_genNumParams g+s /\
   ALL(\a. source_fvarRange a<=source_genNumParams g+s)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   ?ty. source_motiveTy g c(LENGTH pre)=SOME ty /\
    st_mem S(interp S cval env(source_readAt(LENGTH pre)(source_motVar g c))phi(source_consValues xs rho))
     (interp S cval env(source_readAt(LENGTH pre)ty)phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`;`c:num`;`s:num`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]SOURCE_READ_PREFIX_MOTIVE_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC) THEN EXISTS_TAC `ty:kexpr` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `source_genNumParams g+s<=LENGTH(pre:kexpr list)` ASSUME_TAC THENL
     [MP_TAC(SPECL[`SourceClassRead(source_genSlots g)[]`;`c:num`;`s:num`]SOURCE_MOTIVE_SLOT_RANK) THEN
      ASM_REWRITE_TAC[SOURCE_READ_SLOTS] THEN STRIP_TAC THEN
      MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`]SOURCE_PREFIX_BINDERS_LENGTH) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LE_ADD_LCANCEL] THEN ASM_MESON_TAC[LT_IMP_LE];ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[LE_EXISTS](ASSUME `source_genNumParams g+s<=LENGTH(pre:kexpr list)`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `extra:num` ASSUME_TAC) THEN
    MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`source_genNumParams g+s`;`ty:kexpr`]SOURCE_MOTIVE_DEPTH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `extra:num`) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`;`c:num`;`s:num`;`S:st_ops`;
      `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]SOURCE_SELECTED_MOTIVE_VALUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CHECKED_SELECTED_MOTIVE_TYPE = prove
 (`!r env g k rc incoming checked cv pre c s S cval phi rho xs.
   source_genPrefix g=pre /\ ALL(\e. source_bvarBound e=0)pre /\
   source_classRecTyOk r env g k rc incoming checked=INR cv /\
   source_prefixBinders g=SOME pre /\ LENGTH(source_genParams g)=source_genNumParams g /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_spineFit S cval env phi rho(source_readFields 0 pre)xs /\
   source_fvarRange(source_getDefault(source_genFormerTys g)c(EBVar 0))<=source_genNumParams g+s /\
   ALL(\a. source_fvarRange a<=source_genNumParams g+s)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   ?ty. source_motiveTy g c(LENGTH pre)=SOME ty /\
    st_mem S(interp S cval env(source_readAt(LENGTH pre)(source_motVar g c))phi(source_consValues xs rho))
     (interp S cval env(source_readAt(LENGTH pre)ty)phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_READ_SELECTED_MOTIVE_TYPE THEN EXISTS_TAC `s:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CHECKED_PREFIX_READING_FRAMES THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`g:source_class_gen`;`k:num`;`rc:source_rec_shape`;
    `incoming:constant_val`;`checked:num`;`cv:constant_val`] THEN ASM_REWRITE_TAC[]);;
let source_read_motive_theorems=[
 "SOURCE_READ_PREFIX_MOTIVE_ENTRY",SOURCE_READ_PREFIX_MOTIVE_ENTRY;
 "SOURCE_READ_SELECTED_MOTIVE_TYPE",SOURCE_READ_SELECTED_MOTIVE_TYPE;
 "SOURCE_CHECKED_SELECTED_MOTIVE_TYPE",SOURCE_CHECKED_SELECTED_MOTIVE_TYPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE READ MOTIVE VERIFIED] %s\n%!" name)source_read_motive_theorems;;
