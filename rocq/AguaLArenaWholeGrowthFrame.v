(** Complete memory framing for the real in-place growth model. The proof
    follows all finite loops and concrete stores, without an assumed frame. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowthFrame AguaLArenaGrowPlaceModel
  AguaLArenaGrowSweepModel AguaLArenaGrowZeroCode AguaLArenaGrowClearModel AguaLArenaGrowTail
  AguaLArenaGrowOriginalModel AguaLArenaReinsertMemoryFrame.
Import X64Words AguaL AguaLArenaGrowthFrame AguaLArenaGrowPlaceModel AguaLArenaGrowSweepModel
  AguaLArenaGrowZeroCode AguaLArenaGrowClearModel AguaLArenaGrowTail AguaLArenaGrowOriginalModel
  AguaLArenaReinsertMemoryFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWholeGrowthFrame.
Local Opaque U W add mul sub.
Theorem sweep_placement_frame a n ob bt i j x v q ranges m :
  GrowthFrame a m (fst (placement a n ob bt i j x v q ranges m)).
Proof.
  unfold placement; destruct (U x<=?U bt); cbn [fst];
    [repeat apply growth_frame_write; apply growth_frame_refl|].
  destruct (eqb j i); cbn [fst]; [apply growth_frame_refl|apply growth_frame_store].
Qed.
Theorem sweep_slot_frame kind a n2 n ob bt i ranges m :
  GrowthFrame a m (fst (sweepSlot kind a n2 n ob bt i ranges m)).
Proof.
  unfold sweepSlot; destruct (U bt<?U (AguaLArenaGrowUpModel.AguaLArenaGrowUpModel.upRead m a ob i));
    [apply sweep_placement_frame|apply growth_frame_refl].
Qed.
Theorem sweep_fuel_frame fuel kind a n2 n ob bt i ranges m :
  GrowthFrame a m (fst (sweepFuel fuel kind a n2 n ob bt i ranges m)).
Proof.
  revert i ranges m; induction fuel as [|fuel IH]; intros i ranges m; [apply growth_frame_refl|].
  cbn [sweepFuel]; eapply growth_frame_trans; [apply sweep_slot_frame|apply IH].
Qed.
Theorem sweep_frame kind a n2 n ob bt i ranges m : GrowthFrame a m (fst (sweep kind a n2 n ob bt i ranges m)).
Proof. unfold sweep; apply sweep_fuel_frame. Qed.
Theorem zero_stores_frame sa tier x offsets m : GrowthFrame (tierA sa tier) m (zeroStoresMem sa m tier x offsets).
Proof.
  revert m; induction offsets as [|i rest IH]; intro m; [apply growth_frame_refl|].
  cbn [zeroStoresMem]; eapply growth_frame_trans; [apply growth_frame_store|apply IH].
Qed.
Theorem zero_blocks_frame sa tier x fuel m : GrowthFrame (tierA sa tier) m (zeroBlocks sa tier x fuel m).
Proof.
  revert x m; induction fuel as [|fuel IH]; intros x m; [apply growth_frame_refl|].
  cbn [zeroBlocks]; eapply growth_frame_trans; [apply zero_stores_frame|apply IH].
Qed.
Theorem clear_memory_frame sa tier m : GrowthFrame (tierA sa tier) m (clearMemory sa tier m).
Proof. unfold clearMemory; eapply growth_frame_trans; [apply growth_frame_store|apply zero_blocks_frame]. Qed.
Theorem after_clear_frame kind a n2 n ob bt m mf : afterClear kind a n2 n ob bt m=Some mf -> GrowthFrame a m mf.
Proof.
  unfold afterClear; intro Run; eapply growth_frame_trans; [apply sweep_frame|eapply ranges_frame; exact Run].
Qed.
Theorem grow_model_frame sa kind tier m mf : growModel sa kind tier m=Some mf -> GrowthFrame (tierA sa tier) m mf.
Proof.
  unfold growModel; destruct (U (sub (len64 m (tierA sa tier)) (W 2))<?
    U (add (AguaLArenaSlots.AguaLArenaSlots.slotOffset sa m tier)
      (mul (mul (AguaLArenaSlots.AguaLArenaSlots.slotCount sa m tier) (W 2)) (W 2)))); [discriminate|].
  intro Run; eapply growth_frame_trans; [apply clear_memory_frame|eapply after_clear_frame; exact Run].
Qed.
Print Assumptions grow_model_frame.
End AguaLArenaWholeGrowthFrame.
