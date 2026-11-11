(** Execute the initial driver allocation guard, including its actual
    decline return. The successful continuation receives the exact
    natural drvNeed bound derived from the machine's unsigned comparison. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Layout X64BranchHoare
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiCall AguaLTrampolineExit
  AguaLDriverGuard AguaLDriverGuardBounds AguaLDriverDecline.
Import ListNotations X64Words X64 X64Layout X64BranchHoare
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiCall AguaLTrampolineExit
  AguaLDriverGuard AguaLDriverGuardBounds AguaLDriverDecline.
Unset Implicit Arguments.
Module AguaLDriverGuardExecution.
Local Opaque Nat.pow abiSlot abiNeed.
Theorem driver_guard_execution program (h:Host program) site declineSite label G t
    base size ip pp sp input pins target original r :
  abiTabOk t=true -> AbiCall base size ip pp sp input pins target original ->
  Segment program site (driverGuardCode (address (drvNeed t)) label) ->
  Segment program declineSite driverDeclineCode -> labels (hostExecutable h) label=addrOf h declineSite ->
  ((drvNeed t<=size)%nat -> Eventually (hostExecutable h) (ReturnedAt G sp original target r)
    (State (driverGuardState (address (drvNeed t)) original) (addrOf h (site+3)))) ->
  Eventually (hostExecutable h) (ReturnedAt G sp original target r) (State original (addrOf h site)).
Proof.
  intros Check Call Code Decline Label Fits.
  pose proof (driver_guard_branch (address (drvNeed t)) label original) as Guard.
  rewrite (driver_guard_bound t base size ip pp sp input pins target original Check Call) in Guard.
  destruct (Nat.ltb size (drvNeed t)) eqn:Bound.
  - eapply Guard; [exact Code|reflexivity|]; intros u ->; rewrite Label.
    eapply driver_decline_run; eassumption.
  - apply Nat.ltb_ge in Bound; eapply Guard; [exact Code|reflexivity|].
    intros u ->; exact (Fits Bound).
Qed.
Print Assumptions driver_guard_execution.
End AguaLDriverGuardExecution.
