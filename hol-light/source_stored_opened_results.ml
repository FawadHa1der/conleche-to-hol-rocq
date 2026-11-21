(* Stored result indices retain the exact original checked constructor
   opening at the declared universe valuation. *)
open Con_leche;;
open Source_stored_opened_fields;;
open Source_stored_raw_result_values;;
open Source_crest_index_values;;
let SOURCE_LFP_STORED_OPENED_RESULTS = prove
 (`!S D m j cv nf cval env phi values vars tail xs.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\ source_lfpCtorResult D m j cv nf /\ source_lfpCtorReturnGuard D m cv nf /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ cv_lparams cv=source_lfpLparams D /\
   Level_substFn phi(source_lfpLparams D)(MAP LParam(source_lfpLparams D))=phi /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
    (\i. st_empty S)(source_lfpParams D)values /\
   source_openPisAtFvars(LENGTH(source_lfpParams D))(cv_type cv)0=SOME(vars,tail) /\ LENGTH(xs:V list)=nf ==>
   MAP(\a. interp S cval env a phi(source_consValues xs(source_consValues values(\i. st_empty S))))
    (source_drop(LENGTH(source_lfpParams D))(source_readCtorResults(LENGTH(source_lfpParams D))nf tail))=
   MAP(\a. interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)a phi
    (source_consValues xs(source_lfpFrame S D phi(source_consValues values(\i. st_empty S))
      (source_lfpCarrier S D phi(source_consValues values(\i. st_empty S))))))
    (source_getDefault(source_lfpResults D m)j[])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_instPisWith(source_nestPhs(LENGTH(source_lfpParams D)))(cv_type cv)=SOME(source_eraseFVarTys tail)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_OPEN_CANONICAL THEN EXISTS_TAC `vars:kexpr list` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX;SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;
    `MAP LParam(source_lfpLparams D)`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`values:V list`;
    `source_eraseFVarTys tail`;`xs:V list`]SOURCE_LFP_STORED_RAW_RESULT_VALUES) THEN
  ASM_REWRITE_TAC[LENGTH_MAP;SOURCE_INSTANTIATE_SELF;SOURCE_READ_CTOR_RESULTS_ERASE]);;
let source_stored_opened_results_theorems=["SOURCE_LFP_STORED_OPENED_RESULTS",SOURCE_LFP_STORED_OPENED_RESULTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED OPENED RESULTS VERIFIED] %s\n%!" name)source_stored_opened_results_theorems;;
