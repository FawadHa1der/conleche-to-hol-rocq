(* Constructor domain readings retain the source replacement telescope.
   The raw constructor remains separate from the normalized operator fields,
   and all semantic readings stay in the datum's frozen interpretation. *)
open Con_leche;;
open Source_stored_lfp_data;;
open Source_field_reading_equality;;
open Source_ctor_domain_reading;;
let SOURCE_LFP_CTOR_DOMAIN = new_definition
 `source_lfpCtorDomain S D m j cv nf <=> ?ds hs crest.
   LENGTH ds=LENGTH(source_lfpParams D) /\ LENGTH hs=source_lfpMembers D /\
   source_boundVariables(APPEND ds hs) /\
   source_nestCrest(source_lfpNames D)(MAP LParam(source_lfpLparams D))ds hs
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=SOME crest /\
   (?fvs result. source_openPisAtFvars nf crest(LENGTH(source_lfpParams D)+source_lfpMembers D)=SOME(fvs,result)) /\
   (!phi params X fs fvs result.
    source_lfpParamSat S D phi params /\
    c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)X /\
    source_nthOption(source_lfpFields D m)j=SOME fs /\
    source_openPisAtFvars nf crest(LENGTH(source_lfpParams D)+source_lfpMembers D)=SOME(fvs,result) ==>
    source_fieldsEqual S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(source_lfpFrame S D phi params X)
     fs(source_readFields(LENGTH(source_lfpParams D)+source_lfpMembers D)(MAP source_fvarTypeD fvs)))`;;
let SOURCE_LFP_CONSTRUCTOR_DOMAINS = new_definition
 `source_lfpConstructorDomains S D env <=> !m j fs.
   m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs ==>
   ?cv nf. source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_lfpCtorDomain S D m j cv nf`;;
let SOURCE_LFP_CONSTRUCTOR_DOMAINS_EXTEND = prove
 (`!S D env next. source_lfpConstructorDomains S D env /\
   (!n ci. Env_find env n=SOME ci ==> Env_find next n=SOME ci) ==>
   source_lfpConstructorDomains S D next`,
  REWRITE_TAC[SOURCE_LFP_CONSTRUCTOR_DOMAINS] THEN MESON_TAC[]);;
let SOURCE_LFP_CONSTRUCTOR_DOMAINS_LOOKUP = prove
 (`!S D env m j fs n cv np nf.
   source_lfpConstructorDomains S D env /\ m<source_lfpMembers D /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_nthOption(source_lfpCtorNames D m)j=SOME n /\ Env_find env n=SOME(CICtor cv np nf) ==>
   cv_name cv=n /\ np=LENGTH(source_lfpParams D) /\ source_lfpCtorDomain S D m j cv nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_lfpConstructorDomains S D env` THEN
  REWRITE_TAC[SOURCE_LFP_CONSTRUCTOR_DOMAINS] THEN
  DISCH_THEN(MP_TAC o SPECL[`m:num`;`j:num`;`fs:kexpr list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `actual:constant_val`(X_CHOOSE_THEN `fields:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `cv_name actual=n` ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `actual:constant_val=cv /\ LENGTH(source_lfpParams D)=np /\ (fields:num)=nf` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `Env_find env(cv_name actual)=SOME(CICtor actual(LENGTH(source_lfpParams D))fields)` THEN
    ASM_REWRITE_TAC[injectivity "option";injectivity "constant_info"] THEN MESON_TAC[];
    ASM_MESON_TAC[]]);;
let source_stored_lfp_ctor_domains_theorems=[
 "SOURCE_LFP_CONSTRUCTOR_DOMAINS_EXTEND",SOURCE_LFP_CONSTRUCTOR_DOMAINS_EXTEND;
 "SOURCE_LFP_CONSTRUCTOR_DOMAINS_LOOKUP",SOURCE_LFP_CONSTRUCTOR_DOMAINS_LOOKUP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED LFP CTOR DOMAINS VERIFIED] %s\n%!" name)source_stored_lfp_ctor_domains_theorems;;
