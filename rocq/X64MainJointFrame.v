(** A joint model may receive a partially defined stack. Initialize
    an unavailable local word before RET and leave a readable one
    unchanged. Caller return bytes, jobs, image and input stay intact. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64ELFMapping X64OutputSteps X64OutputFrame X64OutputBytes X64MainArgvReturn
  X64MainClose X64MainRegionCall X64MainReadBytes X64MainReadWitness
  X64MainReadComplete X64MainRegionInput AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64ELFMapping X64OutputSteps X64OutputFrame X64OutputBytes X64MainArgvReturn
  X64MainClose X64MainRegionCall X64MainReadBytes X64MainReadWitness
  X64MainReadComplete X64MainRegionInput AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainJointFrame.

Definition StackRoom b sp :=
  0 <= b /\ 2642696+b <= Z.of_nat sp /\ Z.of_nat (sp+248) < wordModulus.

Definition seed m x v := store 8 m (address x) (U v).
Definition ensure m x :=
  match load 8 m (address x) with
  | Some _ => m
  | None => seed m x (W 0)
  end.
Definition answer req m result := setReg (setMem req m) RAX result.

Local Opaque W U store load.

Lemma seed_read m x v : load 8 (seed m x v) (address x) = Some (U v).
Proof. unfold seed. apply load_store_word. Qed.

Lemma ensure_read m x : exists v, load 8 (ensure m x) (address x) = Some v.
Proof.
  unfold ensure. destruct (load 8 m (address x)) as [v|] eqn:E.
  - exists v. exact E.
  - exists (U (W 0)). apply seed_read.
Qed.

Lemma seed_frame f b sp req x v result :
  StackRoom b sp -> (sp+8 <= x <= sp+240)%nat ->
  regs req RSP = address sp -> ImageAt f b (dmem req) ->
  FileAt f 1495782 returnAccept ->
  RetFrame b req (answer req (seed (dmem req) x v) result) (site b 1499878).
Proof.
  intros (Low & Above & Top) Slot Pos Image File.
  assert (After : ImageAt f b (seed (dmem req) x v)).
  { unfold seed. apply keep_store; [exact Low|lia|lia|exact Image]. }
  split; [exact (fresh_ret _ _ _ File After)|]. split; [reflexivity|]. split.
  - intros i I. rewrite Pos. change (seed (dmem req) x v (offset (address sp) i) =
      dmem req (offset (address sp) i)).
    unfold seed. apply store_word_frame. intros j J.
    exact (apart_locals sp x ltac:(lia) ltac:(lia) ltac:(lia) i j I J).
  - intros a pos Range. rewrite (Image a pos Range). exact (After a pos Range).
Qed.

Lemma seed_local sp x y m v :
  Z.of_nat (sp+248) < wordModulus ->
  (x <= sp+240)%nat -> (y <= sp+240)%nat ->
  (x+8 <= y \/ y+8 <= x)%nat ->
  load 8 (seed m x v) (address y) = load 8 m (address y).
Proof.
  intros Top X Y Apart. unfold seed. apply store_preserves_disjoint_word.
  apply apart_locals; lia.
Qed.

Lemma ensure_close f b sp req x result :
  StackRoom b sp -> (sp+8 <= x <= sp+32)%nat ->
  regs req RSP = address sp -> ImageAt f b (dmem req) ->
  FileAt f 1495782 returnAccept ->
  CloseFrame b sp req (answer req (ensure (dmem req) x) result) (site b 1499878).
Proof.
  intros Stack Slot Pos Image File.
  unfold ensure. destruct (load 8 (dmem req) (address x)).
  - split.
    + split; [exact (fresh_ret _ _ _ File Image)|]. split; [reflexivity|].
      split; intros; reflexivity.
    + repeat split; reflexivity.
  - split.
    + exact (seed_frame f b sp req x (W 0) result Stack ltac:(lia) Pos Image File).
    + split; [reflexivity|]. split; [reflexivity|].
      exact (seed_local sp x (sp+40)%nat (dmem req) (W 0)
        (proj2 (proj2 Stack)) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.

Lemma ensure_prefix b sp x m ptr input :
  StackRoom b sp -> (sp <= x <= sp+240)%nat ->
  Located b sp ptr input -> PrefixFrame ptr input m (ensure m x).
Proof.
  intros (_ & _ & Top) Slot [_ Gap] i I.
  unfold ensure. destruct (load 8 m (address x)); [reflexivity|].
  unfold seed. apply store_word_frame. exact (outside_call x ptr input i ltac:(lia) ltac:(lia) I).
Qed.

End X64MainJointFrame.
Print Assumptions X64MainJointFrame.seed_frame X64MainJointFrame.ensure_close
  X64MainJointFrame.ensure_prefix.
