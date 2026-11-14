(* The actual generated rule chooses a minor whose prefix value has the
   ordinary generated dependent type; constructor lookup follows uniqueness. *)
open Con_leche;;
open Source_minor_selection;;
open Source_prefix_ordinary;;
let SOURCE_GENERATED_RULE_SELECTED = prove
 (`!g recOf us c x rhs. source_classGenRule g recOf us c x=SOME rhs ==>
   ?found. source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
    (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found`,
  REWRITE_TAC[SOURCE_CLASS_GEN_RULE;LET_DEF;LET_END_DEF;SOURCE_OPTION_BIND_SOME] THEN MESON_TAC[]);;
let SOURCE_SELECTED_ORDINARY_MINOR_TYPE = prove
 (`!g pre c x found S cval env phi rho values.
   source_prefixBinders g=SOME pre /\ LENGTH(source_genParams g)=source_genNumParams g /\
   source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
    (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found /\
   source_nameNodup(MAP(\x. cv_name(source_ctorVal x))(source_getDefault(source_genCtors g)c [])) /\
   MEM x(source_getDefault(source_genCtors g)c []) /\
   source_rawFieldFrames 0 pre /\ source_spineFit S cval env phi rho(source_readFields 0 pre)values /\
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
    `phi:kname->num`;`rho:num->V`;`values:V list`]SOURCE_PREFIX_ORDINARY_MINOR) THEN ASM_REWRITE_TAC[]);;
let source_selected_minor_theorems=[
 "SOURCE_GENERATED_RULE_SELECTED",SOURCE_GENERATED_RULE_SELECTED;
 "SOURCE_SELECTED_ORDINARY_MINOR_TYPE",SOURCE_SELECTED_ORDINARY_MINOR_TYPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SELECTED MINOR VERIFIED] %s\n%!" name)source_selected_minor_theorems;;
