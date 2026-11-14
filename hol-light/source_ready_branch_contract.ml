(* Expose the selected motive, actual result indices and named constructor
   in the ordinary branch contract obtained from accepted generation. *)
open Con_leche;;
open Source_ready_branch_values;;
open Source_ordinary_bounded_reading;;
let SOURCE_READY_ORDINARY_BRANCH_CONTRACT = prove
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
    (st_app S(spine_apps S(interp S cval env(source_readAt(LENGTH(source_genPrefix g))(source_motVar g c))phi(source_consValues prefix rho))
      (MAP(\e. interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)e)
        phi(source_consValues fields(source_consValues prefix rho)))
       (source_drop(source_majorNumParams(source_getDefault(source_genClasses g)c source_defaultMajor))(getAppArgs res))))
     (spine_apps S(source_projectionHead S cval env phi(cv_name(source_ctorVal x))(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
      (APPEND(MAP(\e. interp S cval env(source_readAt(LENGTH(source_genPrefix g))e)phi(source_consValues prefix rho))
        (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))fields)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_ctorNumFields x /\ LENGTH(fields:V list)=source_ctorNumFields x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];
      MP_TAC(SPECL[`source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs)`;`S:st_ops`;
        `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues prefix rho`;`fields:V list`]SOURCE_SPINE_FIT_LENGTH) THEN
      ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP] THEN ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH]];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`found:num#source_class_slot`]SOURCE_READY_FOUND_MOTIVE_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`]SOURCE_READY_CLASS_ARGUMENT_BOUNDS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`LENGTH(source_genPrefix g)`;
    `fvs:kexpr list`;`res:kexpr`;`fields:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`source_consValues prefix rho`]SOURCE_ORDINARY_CONCLUSION_BOUNDED_READING) THEN
  ASM_REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;SOURCE_PROJECTION_HEAD_RHO] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `g:source_class_gen`;`c:num`;`x:source_class_ctor`;`found:num#source_class_slot`;`fvs:kexpr list`;
    `res:kexpr`;`ws:kexpr list`;`prefix:V list`;`fields:V list`]SOURCE_READY_ORDINARY_BRANCH_MEMBER) THEN
  ASM_REWRITE_TAC[SOURCE_READ_AT]);;
let source_ready_branch_contract_theorems=["SOURCE_READY_ORDINARY_BRANCH_CONTRACT",SOURCE_READY_ORDINARY_BRANCH_CONTRACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Open theorem in "^name);
 Printf.printf "[SOURCE READY BRANCH CONTRACT VERIFIED] %s\n%!" name)source_ready_branch_contract_theorems;;
