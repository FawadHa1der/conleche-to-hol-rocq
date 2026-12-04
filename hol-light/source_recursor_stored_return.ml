(* Source-only reverse transport at one actual generated recursor input.
   The stored index fit is converted back to the generated telescope;
   grading of the checked whole type then identifies its major carrier.
   Neither the generated index fit, its lengths, major grading, nor a
   completed GraphRecKit is an input. No fuel bound occurs in this lemma.
   This is a local domain correspondence, not a whole-kit/fold endpoint.
   Uncompiled and unsealed: no HOL execution is claimed. *)
open Con_leche;;
open Source_recursor_stored_indices;;
open Source_recursor_major_grading;;
open Source_recursor_typed_carrier;;
open Source_recursor_input_fit;;

let SOURCE_STORED_RECURSOR_INPUT_RETURN = prove
 (`!g c slot fvs major ty S cval env phi rho prefix indices D m cv caps v.
   SetTheory S /\ EnvModel_pred S env cval /\ source_generationReady g /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot /\
   source_classGenRecTy g c=SOME ty /\
   GradedDenoted S cval env(source_readAt 0 ty)phi rho /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_lfpFormerEntry D env m(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))cv caps /\
   source_lfpFormerValues S D env cval /\
   source_nthOption(source_lfpNames D)m=SOME(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH(cv_lparams cv) /\
   source_getDefault(source_genFormerTys g)c(EBVar 0)=source_instantiateLevels(cv_lparams cv)
    (source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))(cv_type cv) /\
   LENGTH(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH(source_lfpParams D) /\
   source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)=LENGTH(source_lfpIndices D m) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
    (source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))
      (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))(\i. st_empty S))
    (source_lfpIndices D m)indices /\
   st_mem S v(st_app S(source_lfpCarrier S D
    (Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
    (source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))
      (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))(\i. st_empty S))m)
    (source_tupW S(source_lfpIndexLevel D
      (Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))m)indices)) ==>
   source_spineFit S cval env phi rho(source_recursorFields g fvs major)
    (APPEND prefix(APPEND indices[v]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `source_spineFit S cval env phi(source_consValues prefix rho)
     (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices`
   ASSUME_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`fvs:kexpr list`;`major:kexpr`;
      `D:source_lfp_datum`;`m:num`;
      `source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)`;
      `cv:constant_val`;`caps:ind_caps`;`S:st_ops`;`cval:kname->(kname->num)->V`;
      `env:kenv`;`phi:kname->num`;`source_consValues prefix rho`;`\i:num. st_empty S`;`indices:V list`]
      SOURCE_GENERATED_STORED_INDEX_FIT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ASM_REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN
   `LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\ LENGTH(indices:V list)=LENGTH(fvs:kexpr list)`
   STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL[`source_readFields 0(source_genPrefix g)`;`S:st_ops`;
        `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`]
        SOURCE_SPINE_FIT_LENGTH) THEN ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH];
      MP_TAC(SPECL[`source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs)`;
        `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
        `source_consValues prefix rho`;`indices:V list`]SOURCE_SPINE_FIT_LENGTH) THEN
      ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP]];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`slot:num`;`fvs:kexpr list`;`major:kexpr`;`ty:kexpr`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `prefix:V list`;`indices:V list`]SOURCE_READY_RECURSOR_MAJOR_GRADED) THEN
  ASM_REWRITE_TAC[SOURCE_GRADEDTY] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`fvs:kexpr list`;`major:kexpr`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues prefix rho`;
    `indices:V list`;`D:source_lfp_datum`;`m:num`;`cv:constant_val`;`caps:ind_caps`]
    SOURCE_TYPED_GENERATED_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`fvs:kexpr list`;`major:kexpr`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `prefix:V list`;`indices:V list`;`v:V`]SOURCE_RECURSOR_INPUT_FIT) THEN
  ASM_REWRITE_TAC[]);;

let source_recursor_stored_return_theorems=[
 "SOURCE_STORED_RECURSOR_INPUT_RETURN",SOURCE_STORED_RECURSOR_INPUT_RETURN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED RECURSOR INPUT RETURN VERIFIED] %s\n%!" name)source_recursor_stored_return_theorems;;
