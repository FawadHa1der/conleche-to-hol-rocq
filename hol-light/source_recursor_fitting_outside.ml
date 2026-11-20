(* The full outside-class input reaches its stored carrier using the
   actual source map and major check, with original signature/arity
   identities and major-domain grading all derived internally. *)
open Con_leche;;
open Source_generator_stored_metadata;;
open Source_recursor_fitting_carrier;;
let SOURCE_FITTING_OUTSIDE_CARRIER = prove
 (`!g c slot fvs major ty S cval env phi rho values D m cv caps p ctors pfvs oldfvs mty cvs.
   SetTheory S /\ EnvModel_pred S env cval /\ source_generationReady g /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   source_lfpFormerEntry D env m(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))cv caps /\
   source_lfpFormerValues S D env cval /\ source_nthOption(source_lfpNames D)m=SOME(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH(cv_lparams cv) /\
   source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\ m<source_lfpMembers D /\
   source_resultMapM(source_classFormerTy env cvs)(source_genClasses g)=INR(source_genFormerTys g) /\
   c<LENGTH(source_genClasses g) /\ getAppFn mty=EConst(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   source_findIndex(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))(source_memberNames p)=NONE /\
   source_targetMajorOf env p ctors pfvs oldfvs mty=INR(source_getDefault(source_genClasses g)c source_defaultMajor) /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot /\ source_classGenRecTy g c=SOME ty /\
   GradedDenoted S cval env(source_readAt 0 ty)phi rho /\
   source_spineFit S cval env phi rho(source_recursorFields g fvs major)values ==>
   ?prefix indices v. values=APPEND prefix(APPEND indices[v]) /\
    LENGTH prefix=LENGTH(source_genPrefix g) /\ LENGTH indices=LENGTH fvs /\
    source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
    source_spineFit S cval env phi(source_consValues prefix rho)(source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices /\
    st_mem S v(st_app S(source_lfpCarrier S D(Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))(source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))(\i. st_empty S))m)
     (source_tupW S(source_lfpIndexLevel D(Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))m)indices)) /\
    interp S cval env(source_recursorResult g c fvs major)phi(source_consValues values rho)=
     st_app S(spine_apps S(interp S cval env(source_readAt(LENGTH(source_genPrefix g))(source_motVar g c))phi(source_consValues prefix rho))indices)v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`m:num`;`source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)`;`cv:constant_val`;`caps:ind_caps`;
    `p:source_block_shape`;`ctors:((constant_val#num)list)list`;`pfvs:kexpr list`;`oldfvs:kexpr list`;`mty:kexpr`;
    `source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)`;`g:source_class_gen`;`cvs:constant_val list`;`c:num`]SOURCE_GENERATOR_STORED_OUTSIDE_METADATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_FITTING_RECURSOR_CARRIER THEN
  MAP_EVERY EXISTS_TAC[`slot:num`;`ty:kexpr`;`caps:ind_caps`] THEN ASM_REWRITE_TAC[]);;
let source_recursor_fitting_outside_theorems=[
 "SOURCE_FITTING_OUTSIDE_CARRIER",SOURCE_FITTING_OUTSIDE_CARRIER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSOR FITTING OUTSIDE VERIFIED] %s\n%!" name)source_recursor_fitting_outside_theorems;;
