(* Actual genMajor opens the original instantiated index telescope. Its
   field fitting is obtained by source parameter substitution, domain by
   domain, without inferring domains from a semantic function space. *)
open Con_leche;;
open Source_declared_field_fit;;
open Source_recursor_major_values;;
let SOURCE_GENERATED_RAW_INDEX_FIT = prove
 (`!g c d fvs major ps raw fs body S cval env phi rho indices.
   source_genMajor g c d=SOME(fvs,major) /\
   source_fvarRange(source_getDefault(source_genFormerTys g)c(EBVar 0))=0 /\
   source_bvarBound(source_getDefault(source_genFormerTys g)c(EBVar 0))=0 /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)
    (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   source_stripPis(LENGTH(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))
     (source_getDefault(source_genFormerTys g)c(EBVar 0))=SOME(ps,raw) /\
   source_stripPis(source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor))raw=SOME(fs,body) ==>
   (source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))indices <=>
    source_spineFit S cval env phi
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)
       (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))rho)fs indices)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`d:num`;`fvs:kexpr list`;`major:kexpr`]SOURCE_GEN_MAJOR_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `tail:kexpr`(X_CHOOSE_THEN `result:kexpr` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC SOURCE_SPECIALIZED_DECLARED_FIELD_FIT THEN
  MAP_EVERY EXISTS_TAC[`source_getDefault(source_genFormerTys g)c(EBVar 0)`;`ps:kexpr list`;`raw:kexpr`;
   `body:kexpr`;`tail:kexpr`;`source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)`;
   `result:kexpr`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_READY_RAW_INDEX_FIT = prove
 (`!g c s fvs major ps raw fs body S cval env phi rho indices.
   source_generationReady g /\ source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   source_stripPis(LENGTH(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))
     (source_getDefault(source_genFormerTys g)c(EBVar 0))=SOME(ps,raw) /\
   source_stripPis(source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor))raw=SOME(fs,body) ==>
   (source_spineFit S cval env phi rho
      (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices <=>
    source_spineFit S cval env phi
     (source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi rho)
       (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))rho)fs indices)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_GENERATED_RAW_INDEX_FIT THEN
  MAP_EVERY EXISTS_TAC[`major:kexpr`;`ps:kexpr list`;`raw:kexpr`;`body:kexpr`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_READY_FORMER_RANGE;SOURCE_READY_SELECTED_FORMER_CLOSED;SOURCE_READY_CLASS_ARGUMENT_BOUNDS]);;
let source_recursor_index_fit_theorems=[
 "SOURCE_GENERATED_RAW_INDEX_FIT",SOURCE_GENERATED_RAW_INDEX_FIT;
 "SOURCE_READY_RAW_INDEX_FIT",SOURCE_READY_RAW_INDEX_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSOR INDEX FIT VERIFIED] %s\n%!" name)source_recursor_index_fit_theorems;;
