(** Equal setup writes preserve a pointwise memory relation and mapped-byte
    ownership. This permits the driver's prior mode store without requiring
    the modified incoming region to remain all zero. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership X64Frames
  AguaLAbiStores AguaLAbiStoreMemory AguaLAbiDescriptorMemory.
Import ListNotations X64Words X64 X64Memory X64MemoryOwnership X64Frames
  AguaLAbiStores AguaLAbiStoreMemory AguaLAbiDescriptorMemory.
Unset Implicit Arguments.
Module AguaLAbiStorePoint.
Lemma put_byte_point m n a b q : m q=n q -> putByte m a b q=putByte n a b q.
Proof. intro Point; unfold putByte; destruct (eqb q a); [reflexivity|exact Point]. Qed.
Lemma store_point count m n a v q : m q=n q -> store count m a v q=store count n a v q.
Proof.
  revert m n a v; induction count as [|count IH]; intros m n a v Point; [exact Point|].
  change (store count (putByte m a (B v)) (add a (W 1)) (v/256) q=
    store count (putByte n a (B v)) (add a (W 1)) (v/256) q).
  apply IH,put_byte_point,Point.
Qed.
Lemma put_byte_ownership m n a b : PreservesOwnership m n -> PreservesOwnership (putByte m a b) (putByte n a b).
Proof.
  intros Keep q Own; unfold Owned,putByte in *; destruct (eqb q a); [exact Own|].
  apply Keep; exact Own.
Qed.
Lemma store_lifts_ownership count m n a v : PreservesOwnership m n ->
  PreservesOwnership (store count m a v) (store count n a v).
Proof.
  revert m n a v; induction count as [|count IH]; intros m n a v Keep; [exact Keep|].
  change (PreservesOwnership (store count (putByte m a (B v)) (add a (W 1)) (v/256))
    (store count (putByte n a (B v)) (add a (W 1)) (v/256))).
  apply IH,put_byte_ownership,Keep.
Qed.
Theorem setup_memory_point registers off values m n q : m q=n q ->
  setupMemory registers off values m q=setupMemory registers off values n q.
Proof.
  revert off m n; induction values as [|v values IH]; intros off m n Point; [exact Point|].
  cbn [setupMemory]; apply IH,store_point,Point.
Qed.
Theorem setup_lifts_ownership registers off values m n : PreservesOwnership m n ->
  PreservesOwnership (setupMemory registers off values m) (setupMemory registers off values n).
Proof.
  revert off m n; induction values as [|v values IH]; intros off m n Keep; [exact Keep|].
  cbn [setupMemory]; apply IH,store_lifts_ownership,Keep.
Qed.
Theorem initialized_store_frame t registers d m a value :
  Frame (region a 8) (setMem d (initializedMemory registers t m))
    (setMem d (initializedMemory registers t (store 8 m a (U value)))).
Proof.
  constructor; [reflexivity| |reflexivity].
  intros q Away; cbn [dmem setMem]; unfold initializedMemory; apply setup_memory_point,store_outside.
  intros j J Eq; apply Away; exists j; auto.
Qed.
Print Assumptions initialized_store_frame.
End AguaLAbiStorePoint.
