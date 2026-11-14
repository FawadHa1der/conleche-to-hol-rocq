(** Actual frontend ID writes retain live string-record allocation bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaNamePoolBounded AguaLArenaStoreReadFrame AguaLFrontIdFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaNamePoolBounded AguaLArenaStoreReadFrame AguaLFrontIdFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontIdPoolBounded.
Theorem front_id_pool_bounded before after : FrontIdFrame before after -> NamePoolBounded before -> NamePoolBounded after.
Proof.
  intros Frame Bound t i Tier Index.
  pose proof(front_id_store_frame CStr before after Frame)as Records.
  rewrite(read_frame_count _ _ _ Records t Tier)in Index.
  rewrite !(read_framed_field _ _ _ t i _ Records).
  unfold poolTop;rewrite(front_id_control _ _ Frame(W 0));[apply Bound;assumption|].
  unfold FrontIdCounter;simpl;intuition discriminate.
Qed.
Theorem front_id_pool_ok before after : FrontIdFrame before after -> PoolOK before -> PoolOK after.
Proof.
  intros Frame OK.
  assert(Top:poolTop after=poolTop before).
  { unfold poolTop;apply(front_id_control _ _ Frame);unfold FrontIdCounter;simpl;intuition discriminate. }
  assert(Saved:poolSavedTop after=poolSavedTop before).
  { unfold poolSavedTop,readWord;rewrite(front_id_arrays _ _ Frame);[reflexivity|unfold FrontIdArray;simpl;intuition discriminate|discriminate]. }
  unfold PoolOK,poolCapacity in *;rewrite Top,Saved,!(front_id_sizes _ _ Frame);exact OK.
Qed.
Print Assumptions front_id_pool_bounded.
Print Assumptions front_id_pool_ok.
End AguaLFrontIdPoolBounded.
