(** Word reads survive explicit external save footprints. Table words use
    physical layout separation; caller words use ordinary interval bounds. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64FullFrame
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions AguaLProtectedMemory AguaLExternalMemoryFrame.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64FullFrame
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions AguaLProtectedMemory AguaLExternalMemoryFrame.
Set Implicit Arguments.
Module AguaLExternalReadFrames.
Theorem full_frame_load A B d u a : FullFrame A B d u ->
  (forall b,(b<8)%nat -> ~B (offset a b)) -> load 8 (dmem u) a=load 8 (dmem d) a.
Proof. intros Frame Outside; apply load_ext; intros b Byte; apply (full_memory Frame),Outside,Byte. Qed.
Theorem external_table_load G A B d u x : LayoutOk G -> HeapDisjointAddresses G B -> FullFrame A B d u ->
  (forall b,(b<8)%nat -> InTable G (x+b)) -> load 8 (dmem u) (address x)=load 8 (dmem d) (address x).
Proof.
  intros L Safe Frame Table; apply (@full_frame_load A B d u _ Frame).
  eapply heap_safe_word; [exact L|exact Safe|exact Table].
Qed.
Theorem region_word_separate base size x : (Z.of_nat (base+size)<wordModulus)%Z ->
  (Z.of_nat (x+8)<wordModulus)%Z -> (x+8<=base \/ base+size<=x)%nat ->
  forall b,(b<8)%nat -> ~region (address base) size (offset (address x) b).
Proof.
  intros BaseFit TargetFit [Before|After] b Byte [j [J Eq]];
    apply (f_equal (fun q=>Z.to_nat (U q))) in Eq;
    rewrite !coordinate_offset in Eq by lia; lia.
Qed.
Theorem external_interval_load A d u base size x : FullFrame A (region (address base) size) d u ->
  (Z.of_nat (base+size)<wordModulus)%Z -> (Z.of_nat (x+8)<wordModulus)%Z ->
  (x+8<=base \/ base+size<=x)%nat ->
  load 8 (dmem u) (address x)=load 8 (dmem d) (address x).
Proof. intros Frame BF TF Separate; eapply full_frame_load; [exact Frame|apply region_word_separate; assumption]. Qed.
Print Assumptions external_table_load.
Print Assumptions external_interval_load.
End AguaLExternalReadFrames.
