(* The installed singleton former selects the actual constructor's native
   syntax and parameter records before any major value is chosen. *)
open Con_leche;;
open Source_block_telescope;;
open Source_stored_lfp_data;;
open Source_stored_lfp_state;;
open Source_stored_lfp_signature;;
open Source_stored_lfp_shape;;
open Source_stored_ctor_syntax;;
open Source_stored_ctor_parameters;;
let SOURCE_LFP_PROJECTION_NATIVE_STATIC = prove
 (`!S D cval env m n fcv caps cn cv np nf.
   source_lfpFormerRecord S D env cval /\ source_lfpTableShape D /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\
   source_lfpCtorParameters S D cval env /\
   source_nthOption(source_lfpNames D)m=SOME n /\ Env_find env n=SOME(CIIndAll fcv caps) /\
   caps_ctors caps=[cn] /\ Env_find env cn=SOME(CICtor cv np nf) ==>
   cv_name cv=cn /\ np=LENGTH(source_lfpParams D) /\
   source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\ source_lfpCtorParamLaw S D cv cval env /\
   cv_lparams cv=source_lfpLparams D /\ cv_lparams fcv=source_lfpLparams D /\
   source_nameNodup(source_lfpLparams D) /\
   caps_nparams caps=LENGTH(source_lfpParams D) /\
   (!phi. Level_eval phi(source_formerSort fcv)=source_lfpLevel D phi) /\
   source_lfpIndices D m=source_formerIndices(LENGTH(source_lfpParams D))fcv`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpFormerEntry D env m n fcv caps` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_FORMER_SYNTAX_LOOKUP THEN
    ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpCtorNames D m=[cn] /\ m<source_lfpMembers D` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_NTH_OPTION_RUN;SOURCE_LFP_MEMBERS];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_lfpCtorNames D m)0=SOME cn` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `source_lfpCtorNames D m=[cn]`;SOURCE_NTH_OPTION;LENGTH;LT_0;EL;HD];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`m:num`;`0`;`cn:kname`]
    SOURCE_LFP_NAMED_CONSTRUCTOR_DOMAIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `actual:constant_val`
    (X_CHOOSE_THEN `fields:num` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`m:num`;`0`;`fs:kexpr list`;
    `cn:kname`;`cv:constant_val`;`np:num`;`nf:num`]SOURCE_LFP_CTOR_SYNTAX_LOOKUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN STRIP_ASSUME_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `m:num`;`0`;`fs:kexpr list`;`cn:kname`;`cv:constant_val`;`np:num`;`nf:num`]
    SOURCE_LFP_CTOR_PARAMETERS_LOOKUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN STRIP_ASSUME_TAC] THEN
  SUBGOAL_THEN `cv_lparams fcv=source_lfpLparams D` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_LEVEL_PARAMS_LOOKUP THEN
    ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_LFP_CTOR_PARAM_LAW;SOURCE_LFP_FORMER_ENTRY]);;
let source_projection_native_static_theorems=[
 "SOURCE_LFP_PROJECTION_NATIVE_STATIC",SOURCE_LFP_PROJECTION_NATIVE_STATIC];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION NATIVE STATIC VERIFIED] %s\n%!" name)source_projection_native_static_theorems;;
