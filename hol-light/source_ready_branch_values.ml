(* The actual selected ordinary minor and generated RHS are typed at their
   unchanged source conclusion. Constructor-field fit is the sole remaining
   carrier-to-original-telescope bridge at this interface. *)
open Con_leche;;
open Source_ready_result_bounds;;
open Source_ordinary_minor_reading;;
open Source_functional_minor_reading;;
open Source_rule_prefix_fit;;
let SOURCE_READY_ORDINARY_BRANCH_MEMBER = prove
 (`!S cval env phi rho g c x found fvs res ws prefix fields.
   SetTheory S /\ source_generationReady g /\
   source_keyFunctional(\x. cv_name(source_ctorVal x))(source_getDefault(source_genCtors g)c []) /\
   MEM x(source_getDefault(source_genCtors g)c []) /\ ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\
   source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
    (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_spineFit S cval env phi(source_consValues prefix rho)
    (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))fields ==>
   st_mem S(spine_apps S(EL(source_genNumParams g+FST found)prefix)fields)
    (interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)(source_ordinaryConclusion g c x fvs res))
      phi(source_consValues fields(source_consValues prefix rho)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`found:num#source_class_slot`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`]
    SOURCE_READY_FUNCTIONAL_MINOR_READING) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`fvs:kexpr list`;`res:kexpr`]SOURCE_READY_OPENED_CTOR_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`found:num#source_class_slot`;`fvs:kexpr list`;`res:kexpr`]
    SOURCE_READY_ORDINARY_CONCLUSION_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues prefix rho`;
    `g:source_class_gen`;`c:num`;`x:source_class_ctor`;`LENGTH(source_genPrefix g)`;`fvs:kexpr list`;`res:kexpr`;`ws:kexpr list`;
    `ty:kexpr`;`EL(source_genNumParams g+FST(found:num#source_class_slot))(prefix:V list)`;`fields:V list`]
    SOURCE_ORDINARY_MINOR_APPLY_READING) THEN ASM_REWRITE_TAC[]);;
let SOURCE_READY_ORDINARY_RULE_MEMBER = prove
 (`!g recOf us c x rhs. source_generationReady g /\
   ALL(source_keyFunctional(\x. cv_name(source_ctorVal x)))(source_genCtors g) /\
   MEM x(source_getDefault(source_genCtors g)c []) /\ ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\
   source_classGenRule g recOf us c x=SOME rhs ==>
   ?fvs res ws.
    source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
    source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
    (!S cval env phi rho prefix fields. SetTheory S /\ LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\
     source_spineFit S cval env phi rho(source_readFields 0(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)))
      (APPEND prefix fields) ==>
     st_mem S(spine_apps S(interp S cval env(source_readAt 0 rhs)phi rho)(APPEND prefix fields))
      (interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)(source_ordinaryConclusion g c x fvs res))
       phi(source_consValues fields(source_consValues prefix rho))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`recOf:num->kname option`;`us:klevel list`;`c:num`;`x:source_class_ctor`;`rhs:kexpr`]
    SOURCE_READY_ORDINARY_RHS_VALUES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `found:num#source_class_slot`(X_CHOOSE_THEN `fvs:kexpr list`
    (X_CHOOSE_THEN `res:kexpr`(X_CHOOSE_THEN `ws:kexpr list` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`res:kexpr`;`ws:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `spine_apps S(interp S cval env(source_readAt 0 rhs)phi rho)(APPEND prefix fields)=
    spine_apps S(EL(source_genNumParams g+FST(found:num#source_class_slot))prefix)fields` SUBST1_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
    source_spineFit S cval env phi(source_consValues prefix rho)
      (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))fields` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_genPrefix g`;`MAP source_fvarTypeD fvs`;`S:st_ops`;`cval:kname->(kname->num)->V`;
      `env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`;`fields:V list`]SOURCE_RULE_PREFIX_FIT) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_READY_ORDINARY_BRANCH_MEMBER THEN EXISTS_TAC `ws:kexpr list` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_GET_DEFAULT] THEN COND_CASES_TAC THENL
   [ASM_MESON_TAC[ALL_EL];REWRITE_TAC[SOURCE_KEY_FUNCTIONAL_EMPTY]]);;
let source_ready_branch_values_theorems=[
 "SOURCE_READY_ORDINARY_BRANCH_MEMBER",SOURCE_READY_ORDINARY_BRANCH_MEMBER;
 "SOURCE_READY_ORDINARY_RULE_MEMBER",SOURCE_READY_ORDINARY_RULE_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Open theorem in "^name);
 Printf.printf "[SOURCE READY BRANCH VALUES VERIFIED] %s\n%!" name)source_ready_branch_values_theorems;;
