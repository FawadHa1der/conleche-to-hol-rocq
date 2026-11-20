(* Grading of the actual generated major supplies its original parameter
   fit. Exact named lookup is used before transferring frozen readings. *)
open Con_leche;;
open Source_named_parameter_fit;;
open Source_recursor_major_values;;
open Source_stored_index_agreement;;
open Source_resolution_fields;;
let SOURCE_GENERATED_MAJOR_NAMED_READING = prove
 (`!g c d fvs major.
   source_genMajor g c d=SOME(fvs,major) ==>
   source_readAt(d+LENGTH fvs)major=
    mkAppN(EConst(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))
      (source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
     (APPEND(MAP(source_readAt(d+LENGTH fvs))(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))
       (MAP(source_readAt(d+LENGTH fvs))fvs))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`d:num`;`fvs:kexpr list`;`major:kexpr`]SOURCE_GEN_MAJOR_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `tail:kexpr`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_READ_MKAPPN;MAP_APPEND] THEN REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN]);;
let SOURCE_GENERATED_PARAMETER_FIT = prove
 (`!g c d fvs major S cval env phi rho indices base cv caps fs body.
   SetTheory S /\ EnvModel_pred S env cval /\ source_generationReady g /\ d=LENGTH(source_genPrefix g) /\
   source_genMajor g c d=SOME(fvs,major) /\ LENGTH(indices:V list)=LENGTH fvs /\
   Env_find env(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))=SOME(CIIndAll cv caps) /\
   LENGTH(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH(cv_lparams cv) /\
   cv_type cv=source_mkPis fs body /\
   LENGTH(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH fs /\
   GradedDenoted S cval env(source_readAt(d+LENGTH fvs)major)phi(source_consValues indices rho) /\
   ~(interp S cval env(source_readAt(d+LENGTH fvs)major)phi(source_consValues indices rho)=st_pt S) ==>
   source_spineFit S cval env
    (Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))base fs
     (MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)
    (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_READY_CLASS_ARGUMENT_BOUNDS];ALL_TAC] THEN
  MP_TAC(SPECL[`source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)`;
    `d:num`;`indices:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]
    SOURCE_BOUNDS_LIST_LIFT_READ) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`d:num`;`fvs:kexpr list`;`major:kexpr`]
    SOURCE_GENERATED_MAJOR_NAMED_READING) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues indices rho`;
    `source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)`;
    `source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)`;`CIIndAll cv caps`;`fs:kexpr list`;`body:kexpr`;
    `MAP(source_readAt(d+LENGTH(fvs:kexpr list)))(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))`;
    `MAP(source_readAt(d+LENGTH fvs))fvs`;`base:num->V`]SOURCE_NAMED_PARAMETER_FIT) THEN
  ASM_REWRITE_TAC[toConstantVal;LENGTH_MAP;GSYM MAP_o;o_DEF] THEN ASM_MESON_TAC[]);;
let source_recursor_parameter_fit_theorems=[
 "SOURCE_GENERATED_MAJOR_NAMED_READING",SOURCE_GENERATED_MAJOR_NAMED_READING;
 "SOURCE_GENERATED_PARAMETER_FIT",SOURCE_GENERATED_PARAMETER_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSOR PARAMETER FIT VERIFIED] %s\n%!" name)source_recursor_parameter_fit_theorems;;
