(* Raw declaration scope and frozen canonical support are independent
   syntax facts. Neither is inferred from semantic field equality. *)
open Con_leche;;
open Source_stored_lfp_ctor_domains;;
open Source_resolution_reading;;
let SOURCE_LFP_CTOR_RAW_SYNTAX = new_definition
 `source_lfpCtorRawSyntax cv <=>
   source_closedWithParams(cv_lparams cv)(cv_type cv) /\ source_nameNodup(cv_lparams cv)`;;
let SOURCE_LFP_CTOR_CANONICAL_SUPPORT = new_definition
 `source_lfpCtorCanonicalSupport D cv <=> !canon.
   source_nestCanonCrest(source_lfpNames D)(MAP LParam(source_lfpLparams D))(LENGTH(source_lfpParams D))
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=SOME canon ==>
   source_constsResolve(source_lfpFrozenEnv D)canon`;;
let SOURCE_LFP_CTOR_UNIFORM = new_definition
 `source_lfpCtorUniform D cv <=> !canon.
   source_nestCanonCrest(source_lfpNames D)(MAP LParam(source_lfpLparams D))(LENGTH(source_lfpParams D))
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=SOME canon ==>
   ~source_nestOcc(source_lfpNames D)0 0 canon`;;
let SOURCE_LFP_CTOR_SYNTAX = new_definition
 `source_lfpCtorSyntax D env <=> !m j fs.
   m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs ==>
   ?cv nf. source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv`;;
let SOURCE_LFP_CTOR_SYNTAX_EXTEND = prove
 (`!D env next. source_lfpCtorSyntax D env /\
   (!n ci. Env_find env n=SOME ci ==> Env_find next n=SOME ci) ==>
   source_lfpCtorSyntax D next`,
  REWRITE_TAC[SOURCE_LFP_CTOR_SYNTAX] THEN MESON_TAC[]);;
let SOURCE_LFP_CTOR_SYNTAX_RETAINED = prove
 (`!D env cval next nextval. source_lfpCtorSyntax D env /\ source_retainedNames cval env nextval next ==>
   source_lfpCtorSyntax D next`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_LFP_CTOR_SYNTAX_EXTEND THEN
  EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_retainedNames cval env nextval next` THEN
  REWRITE_TAC[SOURCE_RETAINED_NAMES;SOURCE_RESOLVED] THEN MESON_TAC[distinctness "option"]);;
let SOURCE_LFP_CTOR_SYNTAX_LOOKUP = prove
 (`!D env m j fs n cv np nf. source_lfpCtorSyntax D env /\ m<source_lfpMembers D /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\ source_nthOption(source_lfpCtorNames D m)j=SOME n /\
   Env_find env n=SOME(CICtor cv np nf) ==>
   cv_name cv=n /\ np=LENGTH(source_lfpParams D) /\
   source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `source_lfpCtorSyntax D env` THEN
  REWRITE_TAC[SOURCE_LFP_CTOR_SYNTAX] THEN
  DISCH_THEN(MP_TAC o SPECL[`m:num`;`j:num`;`fs:kexpr list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `actual:constant_val`(X_CHOOSE_THEN `fields:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `cv_name actual=n` ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `actual:constant_val=cv /\ LENGTH(source_lfpParams D)=np /\ (fields:num)=nf` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `Env_find env(cv_name actual)=SOME(CICtor actual(LENGTH(source_lfpParams D))fields)` THEN
    ASM_REWRITE_TAC[injectivity "option";injectivity "constant_info"] THEN MESON_TAC[];
    ASM_MESON_TAC[]]);;
let source_stored_ctor_syntax_theorems=[
 "SOURCE_LFP_CTOR_SYNTAX_EXTEND",SOURCE_LFP_CTOR_SYNTAX_EXTEND;
 "SOURCE_LFP_CTOR_SYNTAX_RETAINED",SOURCE_LFP_CTOR_SYNTAX_RETAINED;
 "SOURCE_LFP_CTOR_SYNTAX_LOOKUP",SOURCE_LFP_CTOR_SYNTAX_LOOKUP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CTOR SYNTAX VERIFIED] %s\n%!" name)source_stored_ctor_syntax_theorems;;
