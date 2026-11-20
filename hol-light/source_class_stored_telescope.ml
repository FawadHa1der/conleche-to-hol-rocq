(* The actual target constructor universe branch and stored successful
   canonical opening determine the generator's original telescope. *)
open Con_leche;;
open Source_stored_raw_telescope;;
open Source_generated_canonical_fields;;
open Source_self_levels;;
let SOURCE_TARGET_CTOR_LEVELS = new_definition
 `source_targetCtorLevels m cv=match source_majorMember m with
   NONE -> source_majorLevels m | SOME i -> MAP LParam(cv_lparams cv)`;;
let SOURCE_TARGET_CTOR_INSTANCE = prove
 (`!m cv. source_targetCtorAt m cv=
   source_instantiateLevels(cv_lparams cv)(source_targetCtorLevels m cv)(cv_type cv)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TARGET_CTOR_AT;SOURCE_TARGET_CTOR_LEVELS] THEN
  STRUCT_CASES_TAC(ISPEC `source_majorMember m`(cases "option")) THEN
  REWRITE_TAC[SOURCE_INSTANTIATE_SELF]);;
let SOURCE_CLASS_STORED_TELESCOPE = prove
 (`!r env p tys rd ms c ca out S D m j.
   source_classCtorOf r env p tys rd ms c ca=INR out /\
   source_lfpCtorDomain S D m j(FST ca)(SND ca) /\ source_lfpCtorRawSyntax(FST ca) /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH(source_lfpLparams D)=LENGTH(cv_lparams(FST ca)) /\
   LENGTH(source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST ca))=LENGTH(source_lfpLparams D) /\
   LENGTH(source_majorArgs(source_getDefault ms c source_defaultMajor))=LENGTH(source_lfpParams D) ==>
   ?ps raw fields result canonical.
    source_stripPis(LENGTH(source_majorArgs(source_getDefault ms c source_defaultMajor)))
     (source_targetCtorAt(source_getDefault ms c source_defaultMajor)(FST ca))=SOME(ps,raw) /\
    source_stripPis(source_ctorNumFields out)raw=SOME(fields,result) /\
    source_instPisWith(source_nestPhs(LENGTH(source_majorArgs(source_getDefault ms c source_defaultMajor))))
     (source_targetCtorAt(source_getDefault ms c source_defaultMajor)(FST ca))=SOME canonical`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
    `ms:source_target_major list`;`c:num`;`ca:constant_val#num`;`out:source_class_ctor`]SOURCE_CLASS_CTOR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`FST(ca:constant_val#num)`;`SND(ca:constant_val#num)`;
    `source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))`]SOURCE_LFP_CTOR_RAW_PARTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `fields:kexpr list`
    (X_CHOOSE_THEN `result:kexpr` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`FST(ca:constant_val#num)`;`SND(ca:constant_val#num)`;
    `source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))`]SOURCE_LFP_CTOR_RAW_SPECIALIZATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `canonical:kexpr`(X_CHOOSE_THEN `cfs:kexpr list`(X_CHOOSE_THEN `cbody:kexpr` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`ps:kexpr list`;`raw:kexpr`;`fields:kexpr list`;`result:kexpr`;`canonical:kexpr`] THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_CTOR_INSTANCE]);;
let source_class_stored_telescope_theorems=[
 "SOURCE_TARGET_CTOR_INSTANCE",SOURCE_TARGET_CTOR_INSTANCE;
 "SOURCE_CLASS_STORED_TELESCOPE",SOURCE_CLASS_STORED_TELESCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS STORED TELESCOPE VERIFIED] %s\n%!" name)source_class_stored_telescope_theorems;;
