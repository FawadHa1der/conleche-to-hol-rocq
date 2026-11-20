(* Frozen canonical support transports actual readings and dependent fits
   at every valuation, including arbitrary candidate-hole frames. No type
   membership or whole-Pi equality is used to recover the field domains. *)
open Con_leche;;
open Source_stored_ctor_syntax_state;;
open Source_stored_lfp_names;;
open Source_resolution_record;;
let SOURCE_LFP_CANONICAL_TRANSPORT = prove
 (`!S D cv cval env canon.
   source_lfpCtorCanonicalSupport D cv /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nestCanonCrest(source_lfpNames D)(MAP LParam(source_lfpLparams D))(LENGTH(source_lfpParams D))
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=SOME canon ==>
   (!phi rho d. interp S cval env(source_readAt d canon)phi rho=
     interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(source_readAt d canon)phi rho) /\
   (!phi rho d nf xs. source_spineFit S cval env phi rho(source_readCtorFields d nf canon)xs <=>
     source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi rho(source_readCtorFields d nf canon)xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_constsResolve(source_lfpFrozenEnv D)canon` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_CANONICAL_SUPPORT];ALL_TAC] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MATCH_MP_TAC SOURCE_RESOLVED_INTERP THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_RESOLVE_READ_AT];
    MATCH_MP_TAC SOURCE_RESOLVED_SPINE_FIT THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_READ_CTOR_FIELDS_RESOLVES]]);;
let SOURCE_LFP_RECORDED_CANONICAL_TRANSPORT = prove
 (`!S env cval blocks D m j fs n cv np nf canon.
   source_lfpSupportedState S env cval blocks /\ source_lfpCtorSyntaxCoverage env blocks /\
   MEM D blocks /\ m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_nthOption(source_lfpCtorNames D m)j=SOME n /\ Env_find env n=SOME(CICtor cv np nf) /\
   source_nestCanonCrest(source_lfpNames D)(MAP LParam(source_lfpLparams D))(LENGTH(source_lfpParams D))
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=SOME canon ==>
   source_closedWithParams(cv_lparams cv)(cv_type cv) /\ source_nameNodup(cv_lparams cv) /\
   ~source_nestOcc(source_lfpNames D)0 0 canon /\ source_constsResolve(source_lfpFrozenEnv D)canon /\
   (!phi rho d. interp S cval env(source_readAt d canon)phi rho=
     interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(source_readAt d canon)phi rho) /\
   (!phi rho d fields xs. source_spineFit S cval env phi rho(source_readCtorFields d fields canon)xs <=>
     source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi rho(source_readCtorFields d fields canon)xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`m:num`;`j:num`;`fs:kexpr list`;`n:kname`;
     `cv:constant_val`;`np:num`;`nf:num`]SOURCE_LFP_CTOR_SYNTAX_LOOKUP) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_CTOR_SYNTAX_COVERAGE];ALL_TAC] THEN
  SUBGOAL_THEN `source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_SUPPORTED_STATE;SOURCE_LFP_NAME_COVERAGE];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX];
    ASM_MESON_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX];
    ASM_MESON_TAC[SOURCE_LFP_CTOR_UNIFORM];
    ASM_MESON_TAC[SOURCE_LFP_CTOR_CANONICAL_SUPPORT];
    ASM_MESON_TAC[SOURCE_LFP_CANONICAL_TRANSPORT];
    ASM_MESON_TAC[SOURCE_LFP_CANONICAL_TRANSPORT]]);;
let source_stored_canonical_transport_theorems=[
 "SOURCE_LFP_CANONICAL_TRANSPORT",SOURCE_LFP_CANONICAL_TRANSPORT;
 "SOURCE_LFP_RECORDED_CANONICAL_TRANSPORT",SOURCE_LFP_RECORDED_CANONICAL_TRANSPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CANONICAL TRANSPORT VERIFIED] %s\n%!" name)source_stored_canonical_transport_theorems;;
