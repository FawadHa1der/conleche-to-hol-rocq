(* At the declared universe valuation, the actual annotated raw opening
   reads exactly the persisted normalized constructor fields. *)
open Con_leche;;
open Source_stored_raw_field_fit;;
open Source_parameter_specialization;;
open Source_crest_field_reading;;
let SOURCE_CLOSED_OPEN_CANONICAL = prove
 (`!n e vars tail. source_fvarRange e=0 /\ source_bvarBound e=0 /\
   source_openPisAtFvars n e 0=SOME(vars,tail) ==>
   source_instPisWith(source_nestPhs n)e=SOME(source_eraseFVarTys tail)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_boundVariables vars /\ LENGTH(vars:kexpr list)=n /\ source_instPisWith vars e=SOME tail`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLOSED_OPEN_BINDINGS;SOURCE_OPEN_PIS_LENGTH;SOURCE_OPEN_PIS_SPECIALIZE];
    ASM_MESON_TAC[SOURCE_CANONICAL_SPECIALIZED]]);;
let SOURCE_LFP_STORED_OPENED_FIELD_FIT = prove
 (`!S D m j cv nf cval env phi values vars tail fs xs.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ cv_lparams cv=source_lfpLparams D /\
   Level_substFn phi(source_lfpLparams D)(MAP LParam(source_lfpLparams D))=phi /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
    (\i. st_empty S)(source_lfpParams D)values /\
   source_openPisAtFvars(LENGTH(source_lfpParams D))(cv_type cv)0=SOME(vars,tail) /\
   source_nthOption(source_lfpFields D m)j=SOME fs ==>
   (source_spineFit S cval env phi(source_consValues values(\i. st_empty S))
     (source_readCtorFields(LENGTH(source_lfpParams D))nf tail)xs <=>
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
     (source_lfpFrame S D phi(source_consValues values(\i. st_empty S))
      (source_lfpCarrier S D phi(source_consValues values(\i. st_empty S))))fs xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_instPisWith(source_nestPhs(LENGTH(source_lfpParams D)))(cv_type cv)=SOME(source_eraseFVarTys tail)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_OPEN_CANONICAL THEN EXISTS_TAC `vars:kexpr list` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX;SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;
    `MAP LParam(source_lfpLparams D)`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`values:V list`;
    `source_eraseFVarTys tail`;`fs:kexpr list`;`xs:V list`]SOURCE_LFP_STORED_RAW_FIELD_FIT) THEN
  ASM_REWRITE_TAC[LENGTH_MAP;SOURCE_INSTANTIATE_SELF;SOURCE_READ_CTOR_ERASE]);;
let source_stored_opened_fields_theorems=[
 "SOURCE_CLOSED_OPEN_CANONICAL",SOURCE_CLOSED_OPEN_CANONICAL;
 "SOURCE_LFP_STORED_OPENED_FIELD_FIT",SOURCE_LFP_STORED_OPENED_FIELD_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED OPENED FIELDS VERIFIED] %s\n%!" name)source_stored_opened_fields_theorems;;
