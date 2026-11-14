(* Exact checked RHS codomain: the selected motive at the original result
   indices and the installed named constructor applied to actual parameters. *)
open Con_leche;;
open Source_ordinary_rule_application;;
open Source_ready_recursor_bounds;;
open Source_ordinary_bounded_reading;;
open Source_ready_result_bounds;;
let SOURCE_READY_ORDINARY_RESULT_READING = prove
 (`!g c s x fvs res fields S cval env phi rho.
   source_generationReady g /\ source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   source_spineFit S cval env phi rho(source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))fields ==>
   interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)
      (source_ordinaryConclusion g c x fvs res))phi(source_consValues fields rho)=
   st_app S(spine_apps S(interp S cval env(source_readAt(LENGTH(source_genPrefix g))(source_motVar g c))phi rho)
    (MAP(\e. interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)e)phi(source_consValues fields rho))
      (source_drop(source_majorNumParams(source_getDefault(source_genClasses g)c source_defaultMajor))(getAppArgs res))))
    (spine_apps S(source_projectionHead S cval env phi(cv_name(source_ctorVal x))
      (source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
     (APPEND(MAP(\e. interp S cval env(source_readAt(LENGTH(source_genPrefix g))e)phi rho)
      (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))fields))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_ctorNumFields x /\ LENGTH(fields:V list)=source_ctorNumFields x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];
      MP_TAC(SPECL[`source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs)`;`S:st_ops`;
       `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`fields:V list`]SOURCE_SPINE_FIT_LENGTH) THEN
      ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP] THEN ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH]];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`s:num`]SOURCE_READY_SELECTED_MOTVAR_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`]SOURCE_READY_CLASS_ARGUMENT_BOUNDS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`LENGTH(source_genPrefix g)`;`fvs:kexpr list`;`res:kexpr`;
   `fields:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]
   SOURCE_ORDINARY_CONCLUSION_BOUNDED_READING) THEN
  ASM_REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;SOURCE_PROJECTION_HEAD_RHO]);;
let SOURCE_READY_STORED_RULE_CONTRACT = prove
 (`!g c s x rhs fvs res S cval env phi rho prefix fields.
   source_generationReady g /\ source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_ordinaryRuleMembership g c x rhs /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   SetTheory S /\ source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_spineFit S cval env phi(source_consValues prefix rho)
     (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))fields ==>
   st_mem S(spine_apps S(interp S cval env(source_readAt 0 rhs)phi rho)(APPEND prefix fields))
    (st_app S(spine_apps S(interp S cval env(source_readAt(LENGTH(source_genPrefix g))(source_motVar g c))phi(source_consValues prefix rho))
      (MAP(\e. interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)e)
        phi(source_consValues fields(source_consValues prefix rho)))
       (source_drop(source_majorNumParams(source_getDefault(source_genClasses g)c source_defaultMajor))(getAppArgs res))))
     (spine_apps S(source_projectionHead S cval env phi(cv_name(source_ctorVal x))(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
      (APPEND(MAP(\e. interp S cval env(source_readAt(LENGTH(source_genPrefix g))e)phi(source_consValues prefix rho))
        (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))fields)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`s:num`;`x:source_class_ctor`;`fvs:kexpr list`;`res:kexpr`;`fields:V list`;
   `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues prefix rho`]
    SOURCE_READY_ORDINARY_RESULT_READING) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`rhs:kexpr`;`fvs:kexpr list`;`res:kexpr`;
   `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`;`fields:V list`]
    SOURCE_ORDINARY_RULE_APPLICATION) THEN ASM_REWRITE_TAC[]);;
let source_ordinary_rule_contract_theorems=[
 "SOURCE_READY_ORDINARY_RESULT_READING",SOURCE_READY_ORDINARY_RESULT_READING;
 "SOURCE_READY_STORED_RULE_CONTRACT",SOURCE_READY_STORED_RULE_CONTRACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ORDINARY RULE CONTRACT VERIFIED] %s\n%!" name)source_ordinary_rule_contract_theorems;;
