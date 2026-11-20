(* Actual GenRecAssembly.genMinorSlot: first matching source prefix slot,
   with the pinned fallback. The selected value comes from prefix fitting. *)
open Con_leche;;
open Source_prefix_recursive_minor;;
open Source_generated_call_values;;
open Source_class_ctor_identity;;
let SOURCE_GENERATED_MINOR_FIND = new_definition
 `source_generatedMinorFind g rd c j=source_find(\s.
   match source_getDefault(source_genSlots g)s source_defaultSlot with
    SourceMinor c' ctor ihs -> c'=source_callClass rd c /\ ctor=cv_name(source_ctorVal(source_callCtor g rd c j))
    | _ -> F)(list_of_seq(\i. i)(LENGTH(source_genSlots g)))`;;
let SOURCE_GENERATED_MINOR_SLOT = new_definition
 `source_generatedMinorSlot g rd c j=match source_generatedMinorFind g rd c j with SOME s -> s | NONE -> 0`;;
let SOURCE_GENERATED_MINOR_VALUE = new_definition
 `source_generatedMinorValue S g rd prefix c j=
   source_getDefault prefix(source_genNumParams g+source_generatedMinorSlot g rd c j)(st_pt S)`;;
let SOURCE_GENERATED_MINOR_SELECTED = prove
 (`!g rd c j s. source_generatedMinorFind g rd c j=SOME s ==>
   s<LENGTH(source_genSlots g) /\ ?ihs.
    source_getDefault(source_genSlots g)s source_defaultSlot=
     SourceMinor(source_callClass rd c)(cv_name(source_ctorVal(source_callCtor g rd c j)))ihs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GENERATED_MINOR_FIND] THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`list_of_seq(\i:num. i)(LENGTH(source_genSlots g))`;
   `\s. match source_getDefault(source_genSlots g)s source_defaultSlot with
    SourceMinor c' ctor ihs -> c'=source_callClass rd c /\ ctor=cv_name(source_ctorVal(source_callCtor g rd c j)) | _ -> F`;
    `s:num`]SOURCE_FIND_SOME) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o REWRITE_RULE[SOURCE_SEQ_MEMBER]) ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num`(CONJUNCTS_THEN2 ASSUME_TAC(SUBST_ALL_TAC o SYM))) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `match source_getDefault(source_genSlots g)s source_defaultSlot with
    SourceMinor c' ctor ihs -> c'=source_callClass rd c /\ ctor=cv_name(source_ctorVal(source_callCtor g rd c j)) | _ -> F` THEN STRUCT_CASES_TAC(ISPEC `source_getDefault(source_genSlots g)s source_defaultSlot`(cases "source_class_slot")) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_GENERATED_MINOR_VALUE_SELECTED = prove
 (`!S g rd prefix c j s. source_generatedMinorFind g rd c j=SOME s /\ source_genNumParams g+s<LENGTH prefix ==>
   source_generatedMinorValue S g rd prefix c j=EL(source_genNumParams g+s)prefix`,
  SIMP_TAC[SOURCE_GENERATED_MINOR_VALUE;SOURCE_GENERATED_MINOR_SLOT;SOURCE_GET_DEFAULT]);;
let SOURCE_GENERATED_MINOR_VALUE_MEMBER = prove
 (`!g rd c j s x S cval env phi rho prefix.
   source_generatedMinorFind g rd c j=SOME s /\ source_callCtor g rd c j=x /\
   source_prefixBinders g=SOME(source_genPrefix g) /\ LENGTH(source_genParams g)=source_genNumParams g /\
   source_keyFunctional(\y. cv_name(source_ctorVal y))(source_getDefault(source_genCtors g)(source_callClass rd c)[]) /\
   MEM x(source_getDefault(source_genCtors g)(source_callClass rd c)[]) /\
   source_rawFieldFrames 0(MAP source_eraseFVarTys(source_genPrefix g)) /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   ALL(\row. source_fvarRange(source_motVar g(FST(SND row)))<=source_genNumParams g+s)(source_ihRows x) /\
   source_fvarRange(source_ctorDeclared x)<=source_genNumParams g+s /\
   source_fvarRange(source_ctorWalked x)<=source_genNumParams g+s /\
   source_fvarRange(source_motVar g(source_callClass rd c))<=source_genNumParams g+s /\
   ALL(\a. source_fvarRange a<=source_genNumParams g+s)
    (source_majorArgs(source_getDefault(source_genClasses g)(source_callClass rd c)source_defaultMajor)) ==>
   ?ty. source_minorTy g(source_callClass rd c)x(LENGTH(source_genPrefix g))=SOME ty /\
    st_mem S(source_generatedMinorValue S g rd prefix c j)
     (interp S cval env(source_readAt(LENGTH(source_genPrefix g))ty)phi(source_consValues prefix rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`c:num`;`j:num`;`s:num`]SOURCE_GENERATED_MINOR_SELECTED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ihmeta:(num#num)list` ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_genNumParams g+s<LENGTH(prefix:V list)` ASSUME_TAC THENL
   [SUBGOAL_THEN `LENGTH(prefix:V list)=source_genNumParams g+LENGTH(source_genSlots g)` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_READ_FIELDS_LENGTH;SOURCE_PREFIX_BINDERS_LENGTH];ASM_REWRITE_TAC[LT_ADD_LCANCEL]];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_GENERATED_MINOR_VALUE_SELECTED] THEN
  MATCH_MP_TAC SOURCE_PREFIX_RECURSIVE_MINOR_READING THEN EXISTS_TAC `cv_name(source_ctorVal x)` THEN EXISTS_TAC `ihmeta:(num#num)list` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_KEY_FUNCTIONAL_FIND THEN ASM_REWRITE_TAC[]);;
let source_generated_minor_values_theorems=[
 "SOURCE_GENERATED_MINOR_SELECTED",SOURCE_GENERATED_MINOR_SELECTED;
 "SOURCE_GENERATED_MINOR_VALUE_SELECTED",SOURCE_GENERATED_MINOR_VALUE_SELECTED;
 "SOURCE_GENERATED_MINOR_VALUE_MEMBER",SOURCE_GENERATED_MINOR_VALUE_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED MINOR VALUES VERIFIED] %s\n%!" name)source_generated_minor_values_theorems;;
