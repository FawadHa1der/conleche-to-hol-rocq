(* Earlier generated binder types keep their reading under the remaining
   prefix arguments; no support assumption is made on constant values. *)
open Con_leche;;
open Source_prefix_membership;;
open Source_hole_satisfaction;;
open Source_former_parameters;;
open Source_field_frames;;
let SOURCE_RAW_FIELD_FRAME_ENTRY = prove
 (`!fs d i. source_rawFieldFrames d fs /\ i<LENGTH fs ==> source_frame(d+i)(EL i fs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH;LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  REWRITE_TAC[SOURCE_RAW_FIELD_FRAMES;LENGTH;LT_SUC;EL;HD;TL;ADD_CLAUSES] THENL [MESON_TAC[];STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL[`SUC d`;`n:num`]) THEN ASM_REWRITE_TAC[ADD_CLAUSES]]);;
let SOURCE_PREFIX_READING_WEAKEN = prove
 (`!xs S cval env phi rho i ty. i<=LENGTH(xs:V list) /\ source_frame i ty ==>
   interp S cval env(source_readAt(LENGTH xs)ty)phi(source_consValues xs rho)=
    interp S cval env(source_readAt i ty)phi(source_consValues(source_take i xs)rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(source_take i(xs:V list))=i` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_TAKE_LENGTH_EQ];ALL_TAC] THEN
  SUBGOAL_THEN `i+LENGTH(source_drop i(xs:V list))=LENGTH xs` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `LENGTH:V list->num`(ISPECL[`xs:V list`;`i:num`]SOURCE_TAKE_DROP)) THEN ASM_REWRITE_TAC[LENGTH_APPEND];ALL_TAC] THEN
  MP_TAC(SPECL[`i:num`;`ty:kexpr`;`source_drop i(xs:V list)`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`source_consValues(source_take i(xs:V list))rho`]SOURCE_HOLE_LIFT_READ) THEN
  ASM_REWRITE_TAC[GSYM SOURCE_CONS_VALUES_APPEND;SOURCE_TAKE_DROP]);;
let SOURCE_FULL_PREFIX_ENTRY = prove
 (`!pre S cval env phi rho xs i. source_rawFieldFrames 0 pre /\
   source_spineFit S cval env phi rho(source_readFields 0 pre)xs /\ i<LENGTH pre ==>
   source_frame i(EL i pre) /\
   st_mem S(EL i xs)(interp S cval env(source_readAt(LENGTH pre)(EL i pre))phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame i(EL i pre)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`pre:kexpr list`;`0`;`i:num`]SOURCE_RAW_FIELD_FRAME_ENTRY) THEN ASM_REWRITE_TAC[ADD_CLAUSES];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `LENGTH(xs:V list)=LENGTH(pre:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_READ_FIELDS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`xs:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`i:num`;`EL i(pre:kexpr list)`]
    SOURCE_PREFIX_READING_WEAKEN) THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[LT_IMP_LE];DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SOURCE_RAW_PREFIX_ENTRY THEN ASM_REWRITE_TAC[]);;
let SOURCE_FULL_PREFIX_MINOR = prove
 (`!g pre s c ctor ihs S cval env phi rho xs.
   source_prefixBinders g=SOME pre /\ s<LENGTH(source_genSlots g) /\
   LENGTH(source_genParams g)=source_genNumParams g /\
   source_getDefault(source_genSlots g)s source_defaultSlot=SourceMinor c ctor ihs /\
   source_rawFieldFrames 0 pre /\ source_spineFit S cval env phi rho(source_readFields 0 pre)xs ==>
   ?x ty. source_find(\x. cv_name(source_ctorVal x)=ctor)(source_getDefault(source_genCtors g)c [])=SOME x /\
    source_minorTy g c x(source_genNumParams g+s)=SOME ty /\ source_frame(source_genNumParams g+s)ty /\
    st_mem S(EL(source_genNumParams g+s)xs)(interp S cval env(source_readAt(LENGTH pre)ty)phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`;`s:num`;`c:num`;`ctor:kname`;`ihs:(num#num)list`]SOURCE_PREFIX_MINOR_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x:source_class_ctor` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC[`x:source_class_ctor`;`EL(source_genNumParams g+s)(pre:kexpr list)`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FULL_PREFIX_ENTRY THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`]SOURCE_PREFIX_BINDERS_LENGTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL]);;
let source_prefix_weakening_theorems=[
 "SOURCE_RAW_FIELD_FRAME_ENTRY",SOURCE_RAW_FIELD_FRAME_ENTRY;
 "SOURCE_PREFIX_READING_WEAKEN",SOURCE_PREFIX_READING_WEAKEN;
 "SOURCE_FULL_PREFIX_ENTRY",SOURCE_FULL_PREFIX_ENTRY;
 "SOURCE_FULL_PREFIX_MINOR",SOURCE_FULL_PREFIX_MINOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PREFIX WEAKENING VERIFIED] %s\n%!" name)source_prefix_weakening_theorems;;
