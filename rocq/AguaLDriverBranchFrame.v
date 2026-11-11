(** Testing the phase-A status and marker changes only flags and RCX.
    The complete compiler result, saved driver state, and memory relation
    therefore remain available on either actual branch. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaLCompileContext AguaLCompilerOutcome
  AguaLDriverFirstReturned AguaLDriverBranches.
Import ListNotations X64Words X64 AguaLCompileContext AguaLCompilerOutcome
  AguaLDriverFirstReturned AguaLDriverBranches.
Unset Implicit Arguments.
Module AguaLDriverBranchFrame.
Theorem driver_observation_preserved t base sp original target d u :
  dmem u=dmem d -> (forall r,r<>RCX -> regs u r=regs d r) ->
  DriverPreserved t base sp original target d -> DriverPreserved t base sp original target u.
Proof.
  intros Memory Registers P; constructor.
  - rewrite Registers by discriminate; exact (driver_preserved_stack _ _ _ _ _ _ P).
  - rewrite Registers by discriminate; exact (driver_preserved_base _ _ _ _ _ _ P).
  - rewrite Registers by discriminate; exact (driver_preserved_rbx _ _ _ _ _ _ P).
  - rewrite Registers by discriminate; exact (driver_preserved_r12 _ _ _ _ _ _ P).
  - rewrite Registers by discriminate; exact (driver_preserved_r13 _ _ _ _ _ _ P).
  - rewrite Registers by discriminate; exact (driver_preserved_r14 _ _ _ _ _ _ P).
  - rewrite Registers by discriminate; exact (driver_preserved_rbp _ _ _ _ _ _ P).
  - rewrite Memory; exact (driver_preserved_words _ _ _ _ _ _ P).
  - rewrite Memory; exact (driver_preserved_ownership _ _ _ _ _ _ P).
Qed.
Theorem driver_observation_outcome G r d u : dmem u=dmem d ->
  (forall reg,reg<>RCX -> regs u reg=regs d reg) -> ProgramOutcome G r d -> ProgramOutcome G r u.
Proof.
  intros Memory Registers Outcome; eapply program_outcome_frame; [exact Memory|
    apply Registers; discriminate|apply Registers; discriminate| |exact Outcome].
  intros [|[|[|[|[|i]]]]]; apply Registers; discriminate.
Qed.
Theorem driver_status_preserved t base sp original target d :
  DriverPreserved t base sp original target d -> DriverPreserved t base sp original target (driverStatusState d).
Proof. apply driver_observation_preserved; intros; reflexivity. Qed.
Theorem driver_marker_preserved t base sp original target d :
  DriverPreserved t base sp original target d -> DriverPreserved t base sp original target (driverMarkerState d).
Proof. apply driver_observation_preserved; [reflexivity|apply driver_marker_register]. Qed.
Theorem driver_status_outcome G r d : ProgramOutcome G r d -> ProgramOutcome G r (driverStatusState d).
Proof. apply driver_observation_outcome; intros; reflexivity. Qed.
Theorem driver_marker_outcome G r d : ProgramOutcome G r d -> ProgramOutcome G r (driverMarkerState d).
Proof. apply driver_observation_outcome; [reflexivity|apply driver_marker_register]. Qed.
Print Assumptions driver_marker_preserved.
Print Assumptions driver_marker_outcome.
End AguaLDriverBranchFrame.
