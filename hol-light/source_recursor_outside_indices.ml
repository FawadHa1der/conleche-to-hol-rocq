(* Outside-class generated fields fit the stored frozen indices using
   successful source operations for both the signature and arity. *)
open Con_leche;;
open Source_generator_stored_metadata;;
open Source_recursor_stored_indices;;
let SOURCE_OUTSIDE_RECURSOR_STORED_INDEX_FIT = prove
 (`!g c fvs major D m n cv caps S cval env phi rho base indices p ctors pfvs oldfvs mty us cvs.
   source_generationReady g /\ source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   source_lfpFormerEntry D env m n cv caps /\ source_lfpTableShape D /\
   source_lfpConstructorDomains S D env /\ m<source_lfpMembers D /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_resultMapM(source_classFormerTy env cvs)(source_genClasses g)=INR(source_genFormerTys g) /\
   c<LENGTH(source_genClasses g) /\ getAppFn mty=EConst n us /\
   source_findIndex n(source_memberNames p)=NONE /\
   source_targetMajorOf env p ctors pfvs oldfvs mty=INR(source_getDefault(source_genClasses g)c source_defaultMajor) /\
   LENGTH(cv_lparams cv)=LENGTH us ==>
   (source_spineFit S cval env phi rho
     (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices <=>
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
     (Level_substFn phi(cv_lparams cv)us)
     (source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi rho)
       (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))base)(source_lfpIndices D m)indices)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
    `p:source_block_shape`;`ctors:((constant_val#num)list)list`;`pfvs:kexpr list`;`oldfvs:kexpr list`;`mty:kexpr`;
    `us:klevel list`;`g:source_class_gen`;`cvs:constant_val list`;`c:num`]SOURCE_GENERATOR_STORED_OUTSIDE_METADATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`fvs:kexpr list`;`major:kexpr`;`D:source_lfp_datum`;`m:num`;
    `n:kname`;`cv:constant_val`;`caps:ind_caps`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`rho:num->V`;`base:num->V`;`indices:V list`]SOURCE_GENERATED_STORED_INDEX_FIT) THEN
  ASM_REWRITE_TAC[]);;
let source_recursor_outside_indices_theorems=[
 "SOURCE_OUTSIDE_RECURSOR_STORED_INDEX_FIT",SOURCE_OUTSIDE_RECURSOR_STORED_INDEX_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSOR OUTSIDE INDICES VERIFIED] %s\n%!" name)source_recursor_outside_indices_theorems;;
