(* A concrete retained construction record supports the actual current
   run in either verified mode, using only lower-fuel current services. *)
open Con_leche;;
open Source_container_recursor_history;;
open Source_prepare_available_construction;;
open Source_container_generated_history;;
open Source_container_stage_available_red;;
open Source_iota_mode_agreement;;
let SOURCE_CONTAINER_GENERATED_AVAILABLE_IOTA = prove
 (`!S runtimeVal runtimeEnv phi runtimeMode fuel
     d e result name us.
   SetTheory S /\ GradedEnvModel S runtimeEnv runtimeVal /\ source_verifiedChecks runtimeMode /\
   source_etaAvailableValues S runtimeVal runtimeEnv /\
   source_runtimeIotaShape runtimeEnv /\
   (!n. n<=fuel ==> source_callsSound S runtimeVal runtimeEnv phi(source_pureKnot runtimeMode n)) /\
   source_containerGeneratedHistory S runtimeVal runtimeEnv name /\
   getAppFn e=EConst name us /\
   source_runIota runtimeMode(source_pureKnot runtimeMode fuel)runtimeEnv d e=INR(SOME result) ==>
   source_redClaim S runtimeVal runtimeEnv phi d e result`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_containerGeneratedHistory S runtimeVal runtimeEnv name` THEN
  REWRITE_TAC[SOURCE_CONTAINER_GENERATED_HISTORY;LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(fun th->let vs,_=strip_exists(concl th) in
    List.fold_right(fun v tac->X_CHOOSE_THEN v tac)vs STRIP_ASSUME_TAC th) THEN
  ASSUME_TAC(REWRITE_RULE[ASSUME `name=cv_name(FST(row:constant_val#source_target_major#kexpr list))`]
    (ASSUME `getAppFn e=EConst name us`)) THEN
  MP_TAC(SPECL[`mode:source_mode`;`runtimeMode:source_mode`;`source_pureKnot runtimeMode fuel`;
    `runtimeEnv:kenv`;`d:num`;`e:kexpr`]SOURCE_RUN_IOTA_VERIFIED_MODES) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(fun th->ASSUME_TAC(TRANS th(ASSUME
      `source_runIota runtimeMode(source_pureKnot runtimeMode fuel)runtimeEnv d e=INR(SOME result)`)))] THEN
  MP_TAC(SPECL(List.map(vsubst[
    `runtimeMode:source_mode`,`coreMode:source_mode`;`fuel:num`,`limit:num`;
    `source_pureKnot runtimeMode fuel`,`calls:source_calls`])
    (fst(strip_forall(concl SOURCE_CONTAINER_STAGE_AVAILABLE_IOTA_RED))))SOURCE_CONTAINER_STAGE_AVAILABLE_IOTA_RED) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;LE_REFL] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let source_container_generated_available_iota_theorems=["SOURCE_CONTAINER_GENERATED_AVAILABLE_IOTA",SOURCE_CONTAINER_GENERATED_AVAILABLE_IOTA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED AVAILABLE IOTA VERIFIED] %s\n%!" name)source_container_generated_available_iota_theorems;;
