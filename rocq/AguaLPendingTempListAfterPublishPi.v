(** The persistent reserve inside pi_ls is separate from the active
    scratch cursor. The allocator places the end in the low cursor,
    the copy writes only the pool, and clearing CTL[1] leaves both
    cursor locations unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLArenaMemory
  AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaPoolCopy0Loop AguaLArenaPoolCopy0Memory
  AguaLArenaPoolCopy0 AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceWrites AguaLPendingSliceBypass AguaLPendingSliceFrontier
  AguaLPendingTempListAfterPiPaths AguaLPendingTempListAfterFrontier
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLArenaMemory
  AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaPoolCopy0Loop AguaLArenaPoolCopy0Memory
  AguaLArenaPoolCopy0 AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterPublishPi.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram abiFuelM W U exec invoke set64 add.
Lemma cleared m :
  alloc0Q (set64 m (tier0 1) (W 1) (W 0)) = alloc0Q m.
Proof.
  unfold alloc0Q,poolTop,poolSavedTop.
  rewrite read_word_set64_index by (intro Eq;exact (AguaLPendingSliceFrontier.apart (eq_sym Eq))).
  rewrite read_word_set64_other by discriminate. reflexivity.
Qed.
Lemma copied m q o n j : alloc0Q (cp0W m q o n j) = alloc0Q m.
Proof.
  unfold alloc0Q,poolTop,poolSavedTop,readWord.
  rewrite !cp0W_other by discriminate. reflexivity.
Qed.
Lemma reserved k base n s replies t :
  PoolSmall (heap s) ->
  invoke P (exec P k) "pool_copy0" [base;n] s = Ok (replies,t) ->
  U (hd (W 0) replies) + U n = U (alloc0Q (heap t)).
Proof.
  intros Small Run.
  destruct (pool_copy0_literal_success _ _ _ _ _ _ _ AguaLPendingSliceBypass.copyCode
    AguaLPendingSliceBypass.allocCode Run) as (_ & Facts & Values & Final).
  destruct (pool_alloc0_geometry _ _ _ _ Small Facts) as (_ & Sum & _).
  rewrite Values,Final,copied.
  rewrite (proj1 (AguaLPendingTempListAfterFrontier.allocated _ _ _ _ Small Facts)).
  rewrite Sum. reflexivity.
Qed.
Theorem cursor input pins k outputs args s o n :
  site abiFuelM (loaded input pins) "pi_ls" (Datatypes.S k) (Call outputs "intern_ls" args) s ->
  evalArgs args s = Ok [o;n] -> U o + U n = U (alloc0Q (heap s)).
Proof.
  intros Path Args. destruct (AguaLPendingTempListAfterPiPaths.source input pins
    _ _ _ _ _ _ Path Args) as (start & vs & out & base & initial & replies & after & Produced).
  destruct Produced as (_ & At & _ & Run & Off & Memory).
  rewrite Off,Memory,cleared.
  exact (reserved _ _ _ _ _ _ (AguaLPendingSliceWrites.small input pins _ _ _ _ At) Run).
Qed.
End AguaLPendingTempListAfterPublishPi.
Print Assumptions AguaLPendingTempListAfterPublishPi.reserved
  AguaLPendingTempListAfterPublishPi.cursor.
