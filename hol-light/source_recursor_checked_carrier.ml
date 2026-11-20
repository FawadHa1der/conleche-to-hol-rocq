(* Actual outside-class checking supplies all selected signature and
   arity data for the typed stored-carrier reading. *)
open Con_leche;;
open Source_generator_stored_metadata;;
open Source_recursor_typed_carrier;;
let SOURCE_CHECKED_OUTSIDE_CARRIER = prove
 (`!g c fvs major S cval env phi rho indices D m cv caps p ctors pfvs oldfvs mty cvs.
   SetTheory S /\ EnvModel_pred S env cval /\ source_generationReady g /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\ LENGTH(indices:V list)=LENGTH(fvs:kexpr list) /\
   source_lfpFormerEntry D env m(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))cv caps /\
   source_lfpFormerValues S D env cval /\ source_nthOption(source_lfpNames D)m=SOME(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH(cv_lparams cv) /\
   source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\ m<source_lfpMembers D /\
   source_resultMapM(source_classFormerTy env cvs)(source_genClasses g)=INR(source_genFormerTys g) /\
   c<LENGTH(source_genClasses g) /\ getAppFn mty=EConst(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   source_findIndex(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))(source_memberNames p)=NONE /\
   source_targetMajorOf env p ctors pfvs oldfvs mty=INR(source_getDefault(source_genClasses g)c source_defaultMajor) /\
   source_spineFit S cval env phi rho(source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices /\
   GradedDenoted S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH(fvs:kexpr list))major)phi(source_consValues indices rho) /\
   st_IsTy S(interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH(fvs:kexpr list))major)phi(source_consValues indices rho)) ==>
   interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH(fvs:kexpr list))major)phi(source_consValues indices rho)=
    st_app S(source_lfpCarrier S D(Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))(source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi rho)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))(\i. st_empty S))m)
     (source_tupW S(source_lfpIndexLevel D(Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))m)indices)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`m:num`;`source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)`;`cv:constant_val`;`caps:ind_caps`;
    `p:source_block_shape`;`ctors:((constant_val#num)list)list`;`pfvs:kexpr list`;`oldfvs:kexpr list`;`mty:kexpr`;
    `source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)`;`g:source_class_gen`;`cvs:constant_val list`;`c:num`]SOURCE_GENERATOR_STORED_OUTSIDE_METADATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_TYPED_GENERATED_CARRIER THEN EXISTS_TAC `caps:ind_caps` THEN ASM_REWRITE_TAC[]);;
let source_recursor_checked_carrier_theorems=[
 "SOURCE_CHECKED_OUTSIDE_CARRIER",SOURCE_CHECKED_OUTSIDE_CARRIER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSOR CHECKED CARRIER VERIFIED] %s\n%!" name)source_recursor_checked_carrier_theorems;;
