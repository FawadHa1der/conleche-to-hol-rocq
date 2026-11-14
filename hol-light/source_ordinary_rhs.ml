(* The exact ordinary generated RHS computes the chosen minor applied to
   the original constructor fields, with the source prefix order preserved. *)
open Con_leche;;
open Source_generated_arguments;;
open Source_ordinary_values;;
let SOURCE_ORDINARY_BODY_VALUE = prove
 (`!g slot n e fvs body prefix fields S cval env phi rho.
   source_openPisAtFvars n e(LENGTH(source_genPrefix g))=SOME(fvs,body) /\
   LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\ LENGTH(fields:V list)=n /\
   source_genNumParams g+slot<LENGTH prefix ==>
   interp S cval env(source_readAt(LENGTH prefix+n)(mkAppN(source_slotVar g slot)fvs))phi
    (source_consValues(APPEND prefix fields)rho)=spine_apps S(EL(source_genNumParams g+slot)prefix)fields`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_READ_MKAPPN;SPINE_INTERP_APPS;GSYM MAP_o;o_DEF] THEN
  SUBGOAL_THEN `interp S cval env(source_readAt(LENGTH prefix+n)(source_slotVar g slot))phi
    (source_consValues(APPEND prefix fields)rho)=EL(source_genNumParams g+slot)prefix` SUBST1_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`slot:num`;`prefix:V list`;`fields:V list`;`S:st_ops`;
     `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_SLOT_PREFIX_VALUE) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[SOURCE_CONS_VALUES_APPEND] THEN
  MATCH_MP_TAC SOURCE_OPEN_PIS_FIELD_VALUES THEN MAP_EVERY EXISTS_TAC[`e:kexpr`;`body:kexpr`] THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_ORDINARY_GENERATED_RHS = prove
 (`!S cval env phi rho g recOf rlvls c x found fvs res ws rhs prefix fields.
   SetTheory S /\ ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\
   source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
    (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\ source_classGenRule g recOf rlvls c x=SOME rhs /\
   source_rawFieldFrames 0(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)) /\
   source_frame(LENGTH(source_genPrefix g)+LENGTH fvs)(mkAppN(source_slotVar g(FST found))fvs) /\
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
    SOURCE_ORDINARY_RULE_APPLY) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_ctorNumFields x` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`FST(found:num#source_class_slot)`;`source_ctorNumFields x`;
    `source_ctorDeclared x`;`fvs:kexpr list`;`res:kexpr`;`prefix:V list`;`fields:V list`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_ORDINARY_BODY_VALUE) THEN
  ASM_REWRITE_TAC[]);;
let source_ordinary_rhs_theorems=[
 "SOURCE_ORDINARY_BODY_VALUE",SOURCE_ORDINARY_BODY_VALUE;
 "SOURCE_ORDINARY_GENERATED_RHS",SOURCE_ORDINARY_GENERATED_RHS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ORDINARY RHS VERIFIED] %s\n%!" name)source_ordinary_rhs_theorems;;
