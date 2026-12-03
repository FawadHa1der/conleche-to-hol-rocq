(* Decoding selects an actual stored constructor record. Syntax and domain
   companions are recovered from persistent coverage at that exact row. *)
open Con_leche;;
open Source_container_ctor_domain_lookup;;
open Source_stored_ctor_syntax;;
open Source_container_lfp_state;;

open Source_fitted_decoded_fields;;
open Source_stored_ctor_syntax_state;;
open Source_stored_lfp_names;;
let SOURCE_CONTAINER_DECODED_STORED_CTOR_RECORD = prove
 (`!S count data levels params member u c j xs env cval blocks.
   source_classDecoded S count data levels params member u(c,(j,xs)) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpCtorSyntaxCoverage env blocks /\
   MEM(data c)blocks /\ member c<source_lfpMembers(data c) ==>
   ?fs cv nf. source_nthOption(source_lfpFields(data c)(member c))j=SOME fs /\
    source_nthOption(source_lfpCtorNames(data c)(member c))j=SOME(cv_name cv) /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams(data c)))nf) /\
    source_lfpCtorDomain S(data c)(member c)j cv nf /\
    source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform(data c)cv /\
    source_lfpCtorCanonicalSupport(data c)cv /\
    source_spineFit S(source_lfpFrozenValues(data c))(source_lfpFrozenEnv(data c))(levels c)
     (source_lfpFrame S(data c)(levels c)(params c)(source_lfpCarrier S(data c)(levels c)(params c)))fs xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`count:num`;`data:num->source_lfp_datum`;`levels:num->kname->num`;
    `params:num->num->V`;`member:num->num`;`u:V`;`c:num`;`j:num`;`xs:V list`]SOURCE_DECODED_STORED_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_lfpCtorSyntax((data:num->source_lfp_datum)c)env` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_SYNTAX_COVERAGE];ALL_TAC] THEN
  UNDISCH_TAC `source_lfpCtorSyntax((data:num->source_lfp_datum)c)env` THEN
  REWRITE_TAC[SOURCE_LFP_CTOR_SYNTAX] THEN
  DISCH_THEN(MP_TAC o SPECL[`(member:num->num)c`;`j:num`;`fs:kexpr list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`fs:kexpr list`;`cv:constant_val`;`nf:num`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `(data:num->source_lfp_datum)c`;`(member:num->num)c`;`j:num`;`fs:kexpr list`;`cv_name cv`;
    `cv:constant_val`;`LENGTH(source_lfpParams((data:num->source_lfp_datum)c))`;`nf:num`]
    SOURCE_LFP_CONTAINER_READING_STATE_CONSTRUCTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_STATE];MESON_TAC[]]);;
let source_container_decoded_ctor_record_theorems=[
 "SOURCE_CONTAINER_DECODED_STORED_CTOR_RECORD",SOURCE_CONTAINER_DECODED_STORED_CTOR_RECORD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER DECODED VERIFIED] %s\n%!" name)source_container_decoded_ctor_record_theorems;;
