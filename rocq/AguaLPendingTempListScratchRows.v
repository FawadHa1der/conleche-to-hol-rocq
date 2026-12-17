(** Scratch rows on the same path as the list publication. The remaining
    storage obligation concerns a reached high-tier store whose physical
    index actually overlaps a live selected slice. *)
From ConLeche Require Import AguaLPendingTempListPiScratch AguaLPendingTempListPiGeometry
  AguaLPendingTempListScratchFresh AguaLPendingTempListPiRows AguaLPendingTempListPiResolved
  AguaLPendingTempListHandoff AguaLPendingDriver.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchRows.

Theorem selected input pins :
  AguaLPendingTempListPiScratch.Stores input pins ->
  AguaLPendingTempListPiRows.Rows input pins.
Proof.
  exact (AguaLPendingTempListPiGeometry.rows input pins
    (AguaLPendingTempListScratchFresh.fresh input pins)).
Qed.

Theorem persistent input pins m count :
  AguaLPendingDriver.Handoff input pins m count ->
  AguaLPendingTempListPiScratch.Stores input pins ->
  AguaLPendingTempListHandoff.Persistent m.
Proof.
  intros Hand Writes.
  exact (AguaLPendingTempListPiResolved.selected_persistent input pins m count
    Hand (selected input pins Writes)).
Qed.
End AguaLPendingTempListScratchRows.
Print Assumptions AguaLPendingTempListScratchRows.selected AguaLPendingTempListScratchRows.persistent.
