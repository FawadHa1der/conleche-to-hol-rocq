(* The actual stored row selects its persistent computation, parameter and
   return companions. Those readings survive final recursor installation. *)
open Con_leche;;
open Source_stored_ctor_values;;
open Source_stored_ctor_parameters;;
open Source_stored_ctor_results;;
open Source_stored_ctor_return_arities;;
open Source_ctor_retained_names;;
let SOURCE_SELECTED_CTOR_LAWS = prove
 (`!S D cval env blocks m j fs cv nf.
   source_lfpCtorValueCoverage S cval env blocks /\ source_lfpCtorParameterCoverage S cval env blocks /\
   source_lfpCtorResultCoverage env blocks /\ source_lfpCtorReturnArityCoverage env blocks /\
   MEM D blocks /\ m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
   Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) ==>
   source_lfpCtorValues S D cval env /\ source_lfpCtorParamLaw S D cv cval env /\
   source_lfpCtorResult D m j cv nf /\ source_lfpCtorReturnArity D m cv nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpCtorValues S D cval env /\ source_lfpCtorParameters S D cval env /\
    source_lfpCtorResults D env /\ source_lfpCtorReturnArities D env` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_VALUE_COVERAGE;SOURCE_LFP_CTOR_PARAMETER_COVERAGE;
      SOURCE_LFP_CTOR_RESULT_COVERAGE;SOURCE_LFP_CTOR_RETURN_ARITY_COVERAGE];ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;`env:kenv`;`m:num`;`j:num`;
      `fs:kexpr list`;`cv_name cv`;`cv:constant_val`;`LENGTH(source_lfpParams D)`;`nf:num`]SOURCE_LFP_CTOR_PARAMETERS_LOOKUP) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`m:num`;`j:num`;`fs:kexpr list`;`cv_name cv`;
      `cv:constant_val`;`LENGTH(source_lfpParams D)`;`nf:num`]SOURCE_LFP_CTOR_RESULTS_LOOKUP) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`m:num`;`j:num`;`fs:kexpr list`;`cv_name cv`;
      `cv:constant_val`;`LENGTH(source_lfpParams D)`;`nf:num`]SOURCE_LFP_CTOR_RETURN_ARITIES_LOOKUP) THEN ASM_REWRITE_TAC[]]);;
let SOURCE_RETAINED_RUNTIME_CTOR_LAWS = prove
 (`!S D cv cval env next out.
   source_lfpFormerRecord S D env cval /\ source_lfpCtorValues S D cval env /\
   source_lfpCtorParamLaw S D cv cval env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   GradedTransfer S cval env next out /\ source_retainedNames cval env next out ==>
   source_lfpFormerRecord S D out next /\ source_lfpCtorValues S D next out /\
   source_lfpCtorParamLaw S D cv next out /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)next out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_FORMER_RECORD_EXTEND THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `source_retainedNames cval env next out` THEN
    REWRITE_TAC[SOURCE_RETAINED_NAMES;SOURCE_RESOLVED] THEN MESON_TAC[distinctness "option"];
    MATCH_MP_TAC SOURCE_LFP_CTOR_VALUES_RETAINED THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LFP_CTOR_PARAM_LAW_RETAINED THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_RETAINED_NAMES_TRANS THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[]]);;
let source_selected_ctor_laws_theorems=[
 "SOURCE_SELECTED_CTOR_LAWS",SOURCE_SELECTED_CTOR_LAWS;
 "SOURCE_RETAINED_RUNTIME_CTOR_LAWS",SOURCE_RETAINED_RUNTIME_CTOR_LAWS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SELECTED CTOR LAWS VERIFIED] %s\n%!" name)source_selected_ctor_laws_theorems;;
