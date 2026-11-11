(** Compose the actual post-phase-A control flow. Nonzero status and a
    result below the marker jump to ca_drv_done; exactly zero status and
    a marked result reach the phase-B argument instructions. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Layout X64BranchHoare AguaLDriverBranches.
Import ListNotations X64Words X64 X64Layout X64BranchHoare AguaLDriverBranches.
Unset Implicit Arguments.
Module AguaLDriverBranchExecution.
Theorem driver_branch_execution program (h:Host program) site label d K :
  Segment program site (driverStatusCode label) -> Segment program (site+2) (driverMarkerCode label) ->
  (regs d RDX<>W 0 -> Eventually (hostExecutable h) K
    (State (driverStatusState d) (labels (hostExecutable h) label))) ->
  (regs d RDX=W 0 -> (U (regs d RAX)<halfModulus)%Z -> Eventually (hostExecutable h) K
    (State (driverMarkerState (driverStatusState d)) (labels (hostExecutable h) label))) ->
  (regs d RDX=W 0 -> (halfModulus<=U (regs d RAX))%Z -> Eventually (hostExecutable h) K
    (State (driverMarkerState (driverStatusState d)) (addrOf h (site+5)))) ->
  Eventually (hostExecutable h) K (State d (addrOf h site)).
Proof.
  intros StatusCode MarkerCode Failed Small Marked.
  pose proof (driver_status_branch label d) as Status.
  destruct (eqb (regs d RDX) (W 0)) eqn:Zero; cbn [negb] in Status.
  - apply eqb_spec in Zero.
    eapply Status; [exact StatusCode|reflexivity|]; intros u ->.
    change (Eventually (hostExecutable h) K (State (driverStatusState d) (addrOf h (site+2)))).
    pose proof (driver_marker_branch label (driverStatusState d)) as Marker.
    rewrite driver_status_register in Marker.
    destruct (Z.ltb (U (regs d RAX)) halfModulus) eqn:Bound.
    + eapply Marker; [exact MarkerCode|reflexivity|]; intros u ->; apply Small; [exact Zero|apply Z.ltb_lt,Bound].
    + eapply Marker; [exact MarkerCode|reflexivity|]; intros u ->.
      change (Eventually (hostExecutable h) K
        (State (driverMarkerState (driverStatusState d)) (addrOf h (site+2+3)))).
      replace (site+2+3)%nat with (site+5)%nat by lia; apply Marked; [exact Zero|apply Z.ltb_ge,Bound].
  - apply eqb_false in Zero; eapply Status; [exact StatusCode|reflexivity|].
    intros u ->; apply Failed,Zero.
Qed.
Print Assumptions driver_branch_execution.
End AguaLDriverBranchExecution.
