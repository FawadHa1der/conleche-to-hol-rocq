(* The selected prefix motive supplies the output-universe contract at
   the actual generated major and index telescope. *)
open Con_leche;;
open Source_motive_selected;;
open Source_generated_major_frames;;
open Source_motive_values;;
let SOURCE_SELECTED_MOTIVE_CODOMAIN = prove
 (`!S cval env phi rho g pre c s xs fvs major indices value.
   SetTheory S /\ source_prefixBinders g=SOME pre /\ LENGTH(source_genParams g)=source_genNumParams g /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_rawFieldFrames 0 pre /\ source_spineFit S cval env phi rho(source_readFields 0 pre)xs /\
   source_frame(source_genNumParams g+s)(source_getDefault(source_genFormerTys g)c(EBVar 0)) /\
   ALL(source_frame(source_genNumParams g+s))(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   source_genMajor g c(LENGTH pre)=SOME(fvs,major) /\
   source_spineFit S cval env phi(source_consValues xs rho)(source_readFields(LENGTH pre)(MAP source_fvarTypeD fvs))indices /\
   st_mem S value(interp S cval env(source_readAt(LENGTH pre+LENGTH fvs)major)phi(source_consValues indices(source_consValues xs rho))) ==>
   st_mem S(st_app S(spine_apps S
     (interp S cval env(source_readAt(LENGTH pre)(source_motVar g c))phi(source_consValues xs rho))indices)value)
    (st_typeU S(Level_eval phi(source_genElim g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_genNumParams g+s<=LENGTH(pre:kexpr list)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`SourceClassRead(source_genSlots g)[]`;`c:num`;`s:num`]SOURCE_MOTIVE_SLOT_RANK) THEN
    ASM_REWRITE_TAC[SOURCE_READ_SLOTS] THEN STRIP_TAC THEN
    MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`]SOURCE_PREFIX_BINDERS_LENGTH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LE_ADD_LCANCEL] THEN ASM_MESON_TAC[LT_IMP_LE];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(LENGTH(pre:kexpr list))(source_getDefault(source_genFormerTys g)c(EBVar 0)) /\
   ALL(source_frame(LENGTH pre))(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_FRAME_MONO THEN EXISTS_TAC `source_genNumParams g+s` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_FRAME_MONO]];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames(LENGTH pre)(MAP source_fvarTypeD fvs) /\ source_frame(LENGTH(pre:kexpr list)+LENGTH fvs)major` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GENERATED_MAJOR_FRAMES THEN MAP_EVERY EXISTS_TAC[`g:source_class_gen`;`c:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`;`c:num`;`s:num`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]SOURCE_SELECTED_MOTIVE_TYPE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE];
      REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_FRAME;SOURCE_WSCOPED_RANGE]];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues xs rho`;
    `g:source_class_gen`;`c:num`;`LENGTH(pre:kexpr list)`;`fvs:kexpr list`;`major:kexpr`;`ty:kexpr`;
    `interp S cval env(source_readAt(LENGTH(pre:kexpr list))(source_motVar g c))phi(source_consValues xs rho)`;
    `indices:V list`;`value:V`]SOURCE_GENERATED_MOTIVE_MEMBER) THEN ASM_REWRITE_TAC[]);;
let SOURCE_SELECTED_MOTIVE_CODOMAIN_TYPE = prove
 (`!S cval env phi rho g pre c s xs fvs major indices value.
   SetTheory S /\ source_prefixBinders g=SOME pre /\ LENGTH(source_genParams g)=source_genNumParams g /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_rawFieldFrames 0 pre /\ source_spineFit S cval env phi rho(source_readFields 0 pre)xs /\
   source_frame(source_genNumParams g+s)(source_getDefault(source_genFormerTys g)c(EBVar 0)) /\
   ALL(source_frame(source_genNumParams g+s))(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   source_genMajor g c(LENGTH pre)=SOME(fvs,major) /\
   source_spineFit S cval env phi(source_consValues xs rho)(source_readFields(LENGTH pre)(MAP source_fvarTypeD fvs))indices /\
   st_mem S value(interp S cval env(source_readAt(LENGTH pre+LENGTH fvs)major)phi(source_consValues indices(source_consValues xs rho))) ==>
   st_IsTy S(st_app S(spine_apps S
     (interp S cval env(source_readAt(LENGTH pre)(source_motVar g c))phi(source_consValues xs rho))indices)value)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `g:source_class_gen`;`pre:kexpr list`;`c:num`;`s:num`;`xs:V list`;`fvs:kexpr list`;`major:kexpr`;`indices:V list`;`value:V`]SOURCE_SELECTED_MOTIVE_CODOMAIN) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]);;
let source_selected_codomain_theorems=[
 "SOURCE_SELECTED_MOTIVE_CODOMAIN",SOURCE_SELECTED_MOTIVE_CODOMAIN;
 "SOURCE_SELECTED_MOTIVE_CODOMAIN_TYPE",SOURCE_SELECTED_MOTIVE_CODOMAIN_TYPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SELECTED CODOMAIN VERIFIED] %s\n%!" name)source_selected_codomain_theorems;;
