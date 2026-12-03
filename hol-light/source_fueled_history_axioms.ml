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
open Source_container_history_axioms;;
open Source_fueled_core;;
let SOURCE_FUELED_HISTORY_AXIOM_INSTALLED = prove
 (`!S cval env mode fuel cv out blocks.
   SetTheory S /\ source_containerHistoryInstalledState S env cval blocks /\ source_verifiedChecks mode /\
   source_runtimeIotaShape out /\ source_checkAxiomStage(source_pureKnot mode fuel)env cv=INR out ==>
   source_containerHistoryInstalledState S out(source_axiomStageReading S cval env cv)blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`source_pureKnot mode fuel`;
    `cv:constant_val`;`out:kenv`;`blocks:source_lfp_datum list`]SOURCE_CONTAINER_HISTORY_AXIOM_COMPANIONS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_containerHistoryInstalledState S env cval blocks`) THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!phi. source_callsSound S cval env phi(source_pureKnot mode fuel)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUELED_HISTORY_CALLS];ALL_TAC] THEN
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
let source_fueled_history_axioms_theorems=[
 "SOURCE_FUELED_HISTORY_AXIOM_INSTALLED",SOURCE_FUELED_HISTORY_AXIOM_INSTALLED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FUELED HISTORY AXIOMS VERIFIED] %s\n%!" name)source_fueled_history_axioms_theorems;;
