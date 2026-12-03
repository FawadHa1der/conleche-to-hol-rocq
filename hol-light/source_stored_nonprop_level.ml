(* The executed non-propositional firing test reads the actual retained
   former. Its accepted metadata invariant forces the stored carrier level. *)
open Con_leche;;
open Source_iota;;
open Source_sort_capability_state;;
open Source_stored_lfp_signature;;
open Source_stored_ctor_return_arities;;
open Source_stored_ctor_raw_head;;
let SOURCE_STORED_NONPROP_LEVEL = prove
 (`!D env m n former caps cv nf us phi.
   source_sortGuardState env /\ source_lfpFormerEntry D env m n former caps /\
   source_nthOption(source_lfpNames D)m=SOME n /\ source_lfpCtorReturnArity D m cv nf /\
   source_iotaCtorNeverProp env cv us ==>
   ~(source_lfpLevel D(Level_substFn phi(cv_lparams former)us)=0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpCtorReturnGuard D m cv nf` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CTOR_RETURN_ARITY_GUARD THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `getAppFn(source_piResult(cv_type cv))=EConst n(MAP LParam(cv_lparams cv))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_STORED_CTOR_RAW_RETURN_HEAD THEN MAP_EVERY EXISTS_TAC[`D:source_lfp_datum`;`m:num`;`nf:num`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ASSUME `source_lfpFormerEntry D env m n former caps`) THEN REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_IOTA_CTOR_NEVER_PROP;
    ASSUME `getAppFn(source_piResult(cv_type cv))=EConst n(MAP LParam(cv_lparams cv))`;
    ASSUME `Env_find env n=SOME(CIIndAll former caps)`](ASSUME `source_iotaCtorNeverProp env cv us`)) THEN
  ONCE_REWRITE_TAC[GSYM(SPEC `Level_substFn phi(cv_lparams former)us`
    (ASSUME `!psi. Level_eval psi(source_formerSort former)=source_lfpLevel D psi`))] THEN
  MATCH_MP_TAC SOURCE_SORT_GUARD_LOOKUP THEN MAP_EVERY EXISTS_TAC[`env:kenv`;`n:kname`;`caps:ind_caps`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_stored_nonprop_level_theorems=["SOURCE_STORED_NONPROP_LEVEL",SOURCE_STORED_NONPROP_LEVEL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED NONPROP LEVEL VERIFIED] %s\n%!" name)source_stored_nonprop_level_theorems;;
