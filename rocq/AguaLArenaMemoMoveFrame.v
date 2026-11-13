(** Four record writes satisfy the existing exact physical growth frame. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowthFrame AguaLArenaMemoLayout
  AguaLArenaMemoMoveMemory AguaLArenaMemoGrowBounds.
Import X64Words AguaL AguaLArenaGrowthFrame AguaLArenaMemoLayout
  AguaLArenaMemoMoveMemory AguaLArenaMemoGrowBounds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoMoveFrame.
Theorem memo_move_frame array m slot epoch key1 key2 value :
  GrowthFrame (tier0 array) m (memoMoveMemory array m slot epoch key1 key2 value).
Proof. unfold memoMoveMemory;repeat apply growth_frame_write;apply growth_frame_refl. Qed.
Theorem memo_frame_slots array m final schema : GrowthFrame (tier0 array) m final -> memoSlots schema final=memoSlots schema m.
Proof. intro Frame;unfold memoSlots,len64;rewrite (growth_sizes _ _ _ Frame);reflexivity. Qed.
Theorem memo_range_frame array m final base count : GrowthFrame (tier0 array) m final ->
  MemoRange array m base count -> MemoRange array final base count.
Proof. intros Frame Range;unfold MemoRange,len64 in *;rewrite (growth_sizes _ _ _ Frame);exact Range. Qed.
Print Assumptions memo_move_frame.
End AguaLArenaMemoMoveFrame.
