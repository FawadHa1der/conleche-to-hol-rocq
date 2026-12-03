(* An arbitrary local constructor fit selects its actual stored row and
   raw syntax. Neither decoding nor membership in the true carrier is used. *)
open Con_leche;;
open Source_stored_lfp_data;;
open Source_ctor_access;;
open Source_hole_spines;;
open Source_stored_lfp_ctor_domains;;
open Source_stored_ctor_syntax;;
open Source_stored_ctor_field_length;;
let SOURCE_LFP_CANDIDATE_FIT_CTOR_RECORD = prove
 (`!S D env phi rho X m idx j xs.
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\
   m<source_lfpMembers D /\ source_lfpFit S D phi rho X m idx j xs ==>
   ?fs cv nf.
    source_nthOption(source_lfpFields D m)j=SOME fs /\
    source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
    source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
     (source_lfpFrame S D phi rho X)fs xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT]
   (ASSUME `source_lfpFit S D phi rho X m idx j xs`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`m:num`;`j:num`;`fs:kexpr list`]
   (REWRITE_RULE[SOURCE_LFP_CTOR_SYNTAX](ASSUME `source_lfpCtorSyntax D env`))) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`m:num`;`j:num`;`fs:kexpr list`;
   `cv_name cv`;`cv:constant_val`;`LENGTH(source_lfpParams D)`;`nf:num`]
   SOURCE_LFP_CONSTRUCTOR_DOMAINS_LOOKUP) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC[`fs:kexpr list`;`cv:constant_val`;`nf:num`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_LFP_TYPED_CANDIDATE_CTOR_RECORD = prove
 (`!S D env phi rho X m idx j xs.
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\
   m<source_lfpMembers D /\ source_lfpFit S D phi rho X m idx j xs /\
   source_lfpParamSat S D phi rho /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi rho)X ==>
   ?fs cv nf.
    source_nthOption(source_lfpFields D m)j=SOME fs /\
    source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
    source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
     (source_lfpFrame S D phi rho X)fs xs /\ LENGTH fs=nf /\ LENGTH xs=nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
   `X:num->V`;`m:num`;`idx:V`;`j:num`;`xs:V list`]SOURCE_LFP_CANDIDATE_FIT_CTOR_RECORD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;
   `phi:kname->num`;`rho:num->V`;`X:num->V`;`fs:kexpr list`]SOURCE_LFP_CTOR_FIELDS_LENGTH) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC[`fs:kexpr list`;`cv:constant_val`;`nf:num`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MP_TAC(SPECL[`fs:kexpr list`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
   `phi:kname->num`;`source_lfpFrame S D phi rho X`;`xs:V list`]SOURCE_SPINE_FIT_LENGTH) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[]]);;
let source_fitted_candidate_ctor_record_theorems=[
 "SOURCE_LFP_CANDIDATE_FIT_CTOR_RECORD",SOURCE_LFP_CANDIDATE_FIT_CTOR_RECORD;
 "SOURCE_LFP_TYPED_CANDIDATE_CTOR_RECORD",SOURCE_LFP_TYPED_CANDIDATE_CTOR_RECORD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED CANDIDATE CTOR RECORD VERIFIED] %s\n%!" name)source_fitted_candidate_ctor_record_theorems;;
