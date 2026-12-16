(** Lift the selected ROM, immediate and promotion calls to the
    installation fold following the concrete pin run. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaCheckerSourceProgram
  AguaLPendingGraphState AguaLPendingPinResources AguaLPendingReady
  AguaLPendingGraphReductions AguaLPendingPinComplete AguaLPendingChildSites.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLPendingGraphState
  AguaLPendingPinResources.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingFoldSites.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram exec invoke W U abiFuelM.

Definition Sites levels base len :=
  forall x fuel first pv pinned,
    lg x = levels -> Observed x base -> Closed x ->
    abiFuelM = Datatypes.S fuel -> heap first = base ->
    invoke P (exec P fuel) "intern_all_pins" [] first = Ok (pv,pinned) ->
    ld64 (heap pinned) (tier0 67) (W 0) = Ok (W (Z.of_nat len)) ->
    Resources (heap pinned) ->
    forall y, Observed y (heap pinned) -> Closed y -> Grows x y ->
      AguaLPendingGraphReductions.Required y 0 len (W 0) (heap pinned).

Theorem sufficient levels base len :
  Sites levels base len -> AguaLPendingPinComplete.Sites levels base len.
Proof.
  intros Calls x fuel first pv pinned At Obs Off Depth Start Run Count Room y Live Shut Grow.
  exact (AguaLPendingGraphReductions.steps _ _ _ _ _
    (Calls x fuel first pv pinned At Obs Off Depth Start Run Count Room y Live Shut Grow)).
Qed.
Theorem prepared input user levels base m count len :
  AguaLPendingReady.Prepared input user levels base m count ->
  Sites levels base len -> AguaLPendingChildSites.Sites levels base len.
Proof.
  intros Ready Calls. exact (AguaLPendingPinComplete.children _ _ _
    (AguaLPendingPinComplete.ready _ _ _ _ _ _ Ready) (sufficient _ _ _ Calls)).
Qed.
End AguaLPendingFoldSites.
Print Assumptions AguaLPendingFoldSites.sufficient AguaLPendingFoldSites.prepared.
