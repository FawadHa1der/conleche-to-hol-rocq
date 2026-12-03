(* Every successful actual axiom branch retains native recursor history and
   stored companions: Quot.sound and sorryAx install nothing; the other
   supported branches insert a fresh axiom with their exact source reading. *)
open Con_leche;;
open Source_container_history_installed_state;;
open Source_container_history_state;;
open Source_container_history_services;;
open Source_container_history_fresh;;
open Source_container_history_fresh_companions;;
open Source_eta_build_fresh_noneta;;
open Source_axiom_stage;;
open Source_axiom_model;;
open Source_axiom_persistence;;
open Source_quotient_stage;;
open Source_declaration_checks;;
open Source_decl_native;;
open Source_structure_declarations;;
open Source_nat_availability;;
let SOURCE_CONTAINER_HISTORY_AXIOM_COMPANIONS = prove
 (`!S cval env r cv out blocks.
   source_containerHistoryInstalledState S env cval blocks /\ source_checkAxiomStage r env cv=INR out ==>
   source_etaBuildValues S(source_axiomStageReading S cval env cv)out /\
   source_containerRecursorHistoryState S(source_axiomStageReading S cval env cv)out /\
   source_lfpContainerSupportedState S out(source_axiomStageReading S cval env cv)blocks /\
   source_lfpContainerStaticState S(source_axiomStageReading S cval env cv)out blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_containerHistoryInstalledState S env cval blocks`) THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;SOURCE_CONTAINER_HISTORY_STATE] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_checkAxiomStage r env cv=INR out`) THEN
  REWRITE_TAC[SOURCE_CHECK_AXIOM_STAGE_RUN] THEN DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[SOURCE_AXIOM_STAGE_READING] THEN ASM_MESON_TAC[SOURCE_CHECK_QUOTIENT_SOUND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find env(cv_name cv)=NONE` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `!w:(kname->num)->V.
    source_etaBuildValues S(extend_cval(cv_name cv)w cval)(MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env)) /\
    source_containerRecursorHistoryState S(extend_cval(cv_name cv)w cval)(MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env)) /\
    source_lfpContainerSupportedState S(MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env))(extend_cval(cv_name cv)w cval)blocks /\
    source_lfpContainerStaticState S(extend_cval(cv_name cv)w cval)(MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env))blocks`
    ASSUME_TAC THENL
   [X_GEN_TAC `w:(kname->num)->V` THEN
    MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`CIAxiom cv`;
      `w:(kname->num)->V`;`blocks:source_lfp_datum list`]SOURCE_CONTAINER_HISTORY_FRESH_COMPANIONS) THEN
    ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIAxiom cv`;
       `w:(kname->num)->V`]SOURCE_ETA_BUILD_VALUES_FRESH_NONETA) THEN
      ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"];
      MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIAxiom cv`;
       `w:(kname->num)->V`]SOURCE_CONTAINER_RECURSOR_HISTORY_FRESH) THEN
      ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"]];ALL_TAC] THEN
  MP_TAC(SPECL[`env:kenv`;`cv:constant_val`;`out:kenv`]SOURCE_CHECK_AXIOM_AFTER_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_AXIOM_STAGE_READING] THEN ASM_MESON_TAC[]);;
let SOURCE_CONTAINER_HISTORY_AXIOM_INSTALLED = prove
 (`!S cval env mode cv out blocks.
   SetTheory S /\ source_containerHistoryInstalledState S env cval blocks /\ source_verifiedChecks mode /\
   source_runtimeIotaShape out /\ source_checkAxiomStage(source_core mode)env cv=INR out ==>
   source_containerHistoryInstalledState S out(source_axiomStageReading S cval env cv)blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`source_core mode`;
    `cv:constant_val`;`out:kenv`;`blocks:source_lfp_datum list`]SOURCE_CONTAINER_HISTORY_AXIOM_COMPANIONS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_containerHistoryInstalledState S env cval blocks`) THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!phi. source_callsSound S cval env phi(source_core mode)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE_CORE];ALL_TAC] THEN
  MP_TAC(ASSUME `source_containerHistoryState S cval env`) THEN REWRITE_TAC[SOURCE_CONTAINER_HISTORY_STATE] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;SOURCE_CONTAINER_HISTORY_STATE] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_AXIOM_STAGE_MODEL];
    ASM_MESON_TAC[SOURCE_AXIOM_STAGE_MODEL];
    ASM_MESON_TAC[SOURCE_AXIOM_STAGE_NATIVE];
    ASM_MESON_TAC[SOURCE_AXIOM_STAGE_NATIVE];
    ASM_MESON_TAC[SOURCE_AXIOM_STAGE_INVARIANT];
    ASM_MESON_TAC[SOURCE_STRUCTURE_AXIOM];
    ASM_MESON_TAC[SOURCE_NAT_GUARDED_AXIOM]]);;
let source_container_history_axioms_theorems=[
 "SOURCE_CONTAINER_HISTORY_AXIOM_COMPANIONS",SOURCE_CONTAINER_HISTORY_AXIOM_COMPANIONS;
 "SOURCE_CONTAINER_HISTORY_AXIOM_INSTALLED",SOURCE_CONTAINER_HISTORY_AXIOM_INSTALLED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NATIVE HISTORY AXIOMS VERIFIED] %s\n%!" name)source_container_history_axioms_theorems;;
