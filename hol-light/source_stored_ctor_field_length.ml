(* Successful raw telescopes determine the stored field count at every
   actual fitted parameter frame and typed primitive candidate. *)
open Con_leche;;
open Source_stored_canonical_telescope;;
open Source_stored_canonical_domains;;
open Source_field_reading_equality;;
open Source_closed_field_telescope;;
let SOURCE_READ_CTOR_FIELDS_LENGTH = prove
 (`!e nf fs body d. source_stripPis nf e=SOME(fs,body) ==>
   LENGTH(source_readCtorFields d nf e)=nf`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`nf:num`;`e:kexpr`;`fs:kexpr list`;`body:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis fs body=e`);GSYM(ASSUME `LENGTH(fs:kexpr list)=nf`)] THEN
  REWRITE_TAC[SOURCE_READ_CTOR_MK_PIS;SOURCE_CLOSED_FIELDS_LENGTH]);;
let SOURCE_LFP_CTOR_FIELDS_LENGTH = prove
 (`!S D m j cv nf phi params X fs.
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
   source_lfpParamSat S D phi params /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)X /\
   source_nthOption(source_lfpFields D m)j=SOME fs ==>
   LENGTH fs=nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]
    SOURCE_LFP_CTOR_CANON_TELESCOPE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `canon:kexpr`(X_CHOOSE_THEN `cfs:kexpr list`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;`canon:kexpr`;
    `phi:kname->num`;`params:num->V`;`X:num->V`;`fs:kexpr list`]SOURCE_LFP_CTOR_CANON_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP SOURCE_FIELDS_EQUAL_LENGTH) THEN
  MP_TAC(SPECL[`canon:kexpr`;`nf:num`;`cfs:kexpr list`;`body:kexpr`;
    `LENGTH(source_lfpParams D)+source_lfpMembers D`]SOURCE_READ_CTOR_FIELDS_LENGTH) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let source_stored_ctor_field_length_theorems=[
 "SOURCE_READ_CTOR_FIELDS_LENGTH",SOURCE_READ_CTOR_FIELDS_LENGTH;
 "SOURCE_LFP_CTOR_FIELDS_LENGTH",SOURCE_LFP_CTOR_FIELDS_LENGTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CTOR FIELD LENGTH VERIFIED] %s\n%!" name)source_stored_ctor_field_length_theorems;;
