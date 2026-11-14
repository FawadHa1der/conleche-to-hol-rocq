(* Actual successful ordinary minor and rule generation feeds the dependent
   telescope semantics. No exported RHS or external rule evaluator is used. *)
open Con_leche;;
open Source_ordinary_generation;;
open Source_minor_values;;
open Source_generated_rule_values;;
let SOURCE_ORDINARY_CONCLUSION = new_definition
 `source_ordinaryConclusion g c x fvs res=
  mkAppN(source_motVar g c)
   (APPEND(source_drop(source_majorNumParams(source_getDefault(source_genClasses g)c source_defaultMajor))(getAppArgs res))
    [mkAppN(EConst(cv_name(source_ctorVal x))(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
      (APPEND(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))fvs)])`;;
let SOURCE_ORDINARY_MINOR_TYPE = prove
 (`!g c x d fvs res ws. ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)d=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws ==>
   source_minorTy g c x d=SOME(source_closeTelescope(MAP source_fvarTypeD fvs)d
    (source_ordinaryConclusion g c x fvs res))`,
  REWRITE_TAC[SOURCE_ORDINARY_CONCLUSION] THEN MESON_TAC[SOURCE_CLASS_ORDINARY_MINOR]);;
let SOURCE_ORDINARY_MINOR_APPLY = prove
 (`!S cval env phi rho g c x d fvs res ws ty branch xs.
   SetTheory S /\ ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)d=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\ source_minorTy g c x d=SOME ty /\
   source_rawFieldFrames d(MAP source_fvarTypeD fvs) /\
   source_frame(d+LENGTH fvs)(source_ordinaryConclusion g c x fvs res) /\
   st_mem S branch(interp S cval env(source_readAt d ty)phi rho) /\
   source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))xs ==>
   st_mem S(spine_apps S branch xs)
    (interp S cval env(source_readAt(d+LENGTH fvs)(source_ordinaryConclusion g c x fvs res))phi(source_consValues xs rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty=source_closeTelescope(MAP source_fvarTypeD fvs)d(source_ordinaryConclusion g c x fvs res)` SUBST_ALL_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`d:num`;`fvs:kexpr list`;`res:kexpr`;`ws:kexpr list`]
      SOURCE_ORDINARY_MINOR_TYPE) THEN ASM_REWRITE_TAC[injectivity "option"] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`MAP source_fvarTypeD fvs`;`d:num`;`source_ordinaryConclusion g c x fvs res`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`branch:V`;`xs:V list`]
    SOURCE_GENERATED_MINOR_APPLY) THEN ASM_REWRITE_TAC[LENGTH_MAP]);;
let SOURCE_ORDINARY_RULE_APPLY = prove
 (`!S cval env phi rho g recOf rlvls c x found fvs res ws rhs xs.
   SetTheory S /\ ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\
   source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
    (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\ source_classGenRule g recOf rlvls c x=SOME rhs /\
   source_rawFieldFrames 0(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)) /\
   source_frame(LENGTH(source_genPrefix g)+LENGTH fvs)(mkAppN(source_slotVar g(FST(found:num#source_class_slot)))fvs) /\
   source_spineFit S cval env phi rho(source_readFields 0(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)))xs ==>
   spine_apps S(interp S cval env(source_readAt 0 rhs)phi rho)xs=
    interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)(mkAppN(source_slotVar g(FST(found:num#source_class_slot)))fvs))
     phi(source_consValues xs rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rhs=source_closeLams(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs))0
    (mkAppN(source_slotVar g(FST(found:num#source_class_slot)))fvs)` SUBST_ALL_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`recOf:num->kname option`;`rlvls:klevel list`;`c:num`;`x:source_class_ctor`;
      `found:num#source_class_slot`;`fvs:kexpr list`;`res:kexpr`;`ws:kexpr list`]SOURCE_CLASS_ORDINARY_RULE) THEN
    ASM_REWRITE_TAC[injectivity "option"] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)`;`0`;
    `mkAppN(source_slotVar g(FST(found:num#source_class_slot)))fvs`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`rho:num->V`;`xs:V list`]SOURCE_GENERATED_LAMS_APPLY) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH_MAP;ADD_CLAUSES]);;
let source_ordinary_values_theorems=[
 "SOURCE_ORDINARY_MINOR_TYPE",SOURCE_ORDINARY_MINOR_TYPE;
 "SOURCE_ORDINARY_MINOR_APPLY",SOURCE_ORDINARY_MINOR_APPLY;
 "SOURCE_ORDINARY_RULE_APPLY",SOURCE_ORDINARY_RULE_APPLY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ORDINARY VALUES VERIFIED] %s\n%!" name)source_ordinary_values_theorems;;
