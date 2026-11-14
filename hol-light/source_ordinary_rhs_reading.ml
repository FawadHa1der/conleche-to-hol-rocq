(* The actual generated ordinary RHS has the exact source lambda reading,
   using the erased annotation frame established by accepted generation. *)
open Con_leche;;
open Source_reading_lambdas;;
open Source_ordinary_rhs;;
let SOURCE_ORDINARY_RULE_APPLY_READING = prove
 (`!S cval env phi rho g recOf rlvls c x found fvs res ws rhs xs.
   SetTheory S /\ ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\
   source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
    (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\ source_classGenRule g recOf rlvls c x=SOME rhs /\
   source_rawFieldFrames 0(MAP source_eraseFVarTys(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs))) /\
   source_fvarRange(mkAppN(source_slotVar g(FST(found:num#source_class_slot)))fvs)<=LENGTH(source_genPrefix g)+LENGTH fvs /\
   source_bvarBound(mkAppN(source_slotVar g(FST found))fvs)=0 /\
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
    `phi:kname->num`;`rho:num->V`;`xs:V list`]SOURCE_GENERATED_LAMS_APPLY_READING) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH_MAP;ADD_CLAUSES]);;
let SOURCE_ORDINARY_GENERATED_RHS_READING = prove
 (`!S cval env phi rho g recOf rlvls c x found fvs res ws rhs prefix fields.
   SetTheory S /\ ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\
   source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
    (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\ source_classGenRule g recOf rlvls c x=SOME rhs /\
   source_rawFieldFrames 0(MAP source_eraseFVarTys(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs))) /\
   source_fvarRange(mkAppN(source_slotVar g(FST found))fvs)<=LENGTH(source_genPrefix g)+LENGTH fvs /\
   source_bvarBound(mkAppN(source_slotVar g(FST found))fvs)=0 /\
   source_spineFit S cval env phi rho(source_readFields 0(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)))
    (APPEND prefix fields) /\
   LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\ LENGTH(fields:V list)=source_ctorNumFields x /\
   source_genNumParams g+FST found<LENGTH prefix ==>
   spine_apps S(interp S cval env(source_readAt 0 rhs)phi rho)(APPEND prefix fields)=
    spine_apps S(EL(source_genNumParams g+FST found)prefix)fields`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `g:source_class_gen`;`recOf:num->kname option`;`rlvls:klevel list`;`c:num`;`x:source_class_ctor`;
    `found:num#source_class_slot`;`fvs:kexpr list`;`res:kexpr`;`ws:kexpr list`;`rhs:kexpr`;`APPEND(prefix:V list)fields`]
    SOURCE_ORDINARY_RULE_APPLY_READING) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_ctorNumFields x` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`FST(found:num#source_class_slot)`;`source_ctorNumFields x`;
    `source_ctorDeclared x`;`fvs:kexpr list`;`res:kexpr`;`prefix:V list`;`fields:V list`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_ORDINARY_BODY_VALUE) THEN
  ASM_REWRITE_TAC[]);;
let source_ordinary_rhs_reading_theorems=[
 "SOURCE_ORDINARY_RULE_APPLY_READING",SOURCE_ORDINARY_RULE_APPLY_READING;
 "SOURCE_ORDINARY_GENERATED_RHS_READING",SOURCE_ORDINARY_GENERATED_RHS_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ORDINARY RHS READING VERIFIED] %s\n%!" name)source_ordinary_rhs_reading_theorems;;
