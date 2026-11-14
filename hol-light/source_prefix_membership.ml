(* Prefix fitting supplies the precise value of each generated binder in
   the valuation containing exactly its preceding arguments. *)
open Con_leche;;
open Source_hole_spines;;
open Source_variable_context;;
open Source_prefix_entries;;
let SOURCE_SPINE_FIT_ENTRY = prove
 (`!fs S cval env phi rho xs i. source_spineFit S cval env phi rho fs xs /\ i<LENGTH fs ==>
   st_mem S(EL i xs)(interp S cval env(EL i fs)phi(source_consValues(source_take i xs)rho))`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH;LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS] THEN
  STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  REWRITE_TAC[EL;HD;TL;SOURCE_TAKE;NOT_SUC;SUC_SUB1;SOURCE_CONS_VALUES;LENGTH;LT_SUC] THEN
  ASM_MESON_TAC[]);;
let SOURCE_RAW_PREFIX_ENTRY = prove
 (`!pre S cval env phi rho xs i. source_spineFit S cval env phi rho(source_readFields 0 pre)xs /\ i<LENGTH pre ==>
   st_mem S(EL i xs)(interp S cval env(source_readAt i(EL i pre))phi(source_consValues(source_take i xs)rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `EL i(source_readFields 0 pre)=source_readAt i(EL i pre)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`pre:kexpr list`;`0`;`i:num`;`EL i(pre:kexpr list)`]SOURCE_READ_FIELDS_NTH) THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION;SOURCE_READ_FIELDS_LENGTH;ADD_CLAUSES;injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL[`source_readFields 0 pre`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`xs:V list`;`i:num`]SOURCE_SPINE_FIT_ENTRY) THEN ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH]);;
let SOURCE_PREFIX_MINOR_MEMBERSHIP = prove
 (`!g pre s c ctor ihs S cval env phi rho xs.
   source_prefixBinders g=SOME pre /\ s<LENGTH(source_genSlots g) /\
   LENGTH(source_genParams g)=source_genNumParams g /\
   source_getDefault(source_genSlots g)s source_defaultSlot=SourceMinor c ctor ihs /\
   source_spineFit S cval env phi rho(source_readFields 0 pre)xs ==>
   ?x ty. source_find(\x. cv_name(source_ctorVal x)=ctor)(source_getDefault(source_genCtors g)c [])=SOME x /\
    source_minorTy g c x(source_genNumParams g+s)=SOME ty /\
    st_mem S(EL(source_genNumParams g+s)xs)(interp S cval env(source_readAt(source_genNumParams g+s)ty)phi
      (source_consValues(source_take(source_genNumParams g+s)xs)rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`;`s:num`;`c:num`;`ctor:kname`;`ihs:(num#num)list`]SOURCE_PREFIX_MINOR_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x:source_class_ctor` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC[`x:source_class_ctor`;`EL(source_genNumParams g+s)(pre:kexpr list)`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_RAW_PREFIX_ENTRY THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`pre:kexpr list`]SOURCE_PREFIX_BINDERS_LENGTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL]);;
let source_prefix_membership_theorems=[
 "SOURCE_SPINE_FIT_ENTRY",SOURCE_SPINE_FIT_ENTRY;
 "SOURCE_RAW_PREFIX_ENTRY",SOURCE_RAW_PREFIX_ENTRY;
 "SOURCE_PREFIX_MINOR_MEMBERSHIP",SOURCE_PREFIX_MINOR_MEMBERSHIP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PREFIX MEMBERSHIP VERIFIED] %s\n%!" name)source_prefix_membership_theorems;;
