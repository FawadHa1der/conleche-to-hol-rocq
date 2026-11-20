(* Exact selected generator metadata is derived from its actual source
   map and the successful outside-major check. *)
open Con_leche;;
open Source_generator_former_origin;;
open Source_generator_outside_metadata;;
open Source_stored_lfp_signature;;
let SOURCE_GENERATOR_STORED_OUTSIDE_METADATA = prove
 (`!S D env m n cv caps p ctors pfvs fvs mty us g cvs c.
   source_lfpFormerEntry D env m n cv caps /\ source_lfpTableShape D /\
   source_lfpConstructorDomains S D env /\ m<source_lfpMembers D /\
   source_resultMapM(source_classFormerTy env cvs)(source_genClasses g)=INR(source_genFormerTys g) /\
   c<LENGTH(source_genClasses g) /\ getAppFn mty=EConst n us /\
   source_findIndex n(source_memberNames p)=NONE /\
   source_targetMajorOf env p ctors pfvs fvs mty=INR(source_getDefault(source_genClasses g)c source_defaultMajor) ==>
   source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)=n /\
   source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)=us /\
   source_majorMember(source_getDefault(source_genClasses g)c source_defaultMajor)=NONE /\
   source_getDefault(source_genFormerTys g)c(EBVar 0)=source_instantiateLevels(cv_lparams cv)us(cv_type cv) /\
   LENGTH(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH(source_lfpParams D) /\
   source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)=LENGTH(source_lfpIndices D m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
    `p:source_block_shape`;`ctors:((constant_val#num)list)list`;`pfvs:kexpr list`;`fvs:kexpr list`;`mty:kexpr`;
    `us:klevel list`;`source_getDefault(source_genClasses g)c source_defaultMajor`]SOURCE_TARGET_OUTSIDE_STORED_COUNTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`env:kenv`;`cvs:constant_val list`;`c:num`;`cv:constant_val`;`caps:ind_caps`]
    SOURCE_GENERATOR_OUTSIDE_FORMER) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY]);;
let source_generator_stored_metadata_theorems=[
 "SOURCE_GENERATOR_STORED_OUTSIDE_METADATA",SOURCE_GENERATOR_STORED_OUTSIDE_METADATA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATOR STORED METADATA VERIFIED] %s\n%!" name)source_generator_stored_metadata_theorems;;
