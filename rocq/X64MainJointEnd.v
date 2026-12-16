(** The mapper chooses one of two disjoint placements on opposite
    sides of a gap as large as the input. It initializes no region
    contents. The trace stops before the checker accesses that region. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64ELFMapping
  X64OutputSteps X64OutputFrame X64OutputBytes X64MainClose X64MainLoop
  X64MainLoopRun X64MainRegionCall X64MainRegionReturn X64MainReadBytes
  X64MainReadLoop X64MainReadComplete X64MainRegionInput X64MainJointFrame
  AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64ELFMapping
  X64OutputSteps X64OutputFrame X64OutputBytes X64MainClose X64MainLoop
  X64MainLoopRun X64MainRegionCall X64MainRegionReturn X64MainReadBytes
  X64MainReadLoop X64MainReadComplete X64MainRegionInput X64MainJointFrame
  AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainJointEnd.

Definition jointClose b sp : CloseService := fun src tgt =>
  let req := machine src in
  pc src = site b 2633360 /\
  tgt = State (answer req (ensure (dmem req) (sp+16)) (W 0)) (site b 1499878).

Definition pick b ptr n :=
  if 2642696+b+regionSize <=? U ptr then 2642696+b else 2642696+b+regionSize+n.

Definition jointMap b sp n : Body := fun src tgt =>
  let req := machine src in
  let base := pick b (regs req R15) n in
  pc src = site b 2633344 /\
  tgt = State (answer req (ensure (dmem req) (sp+8)) (W base)) (site b 1499878).

Local Opaque W U load store.

Lemma close_model f b sp mode desc input :
  StackRoom b sp -> FileAt f 1495782 returnAccept ->
  Closes (jointClose b sp) f b sp mode desc input.
Proof.
  intros Stack File ptr req Loc (_ & _ & _ & Pos & _ & _ & Image) _.
  exists (answer req (ensure (dmem req) (sp+16)) (W 0)),(site b 1499878).
  split; [split; reflexivity|]. split.
  - exact (ensure_close f b sp req (sp+16)%nat (W 0) Stack ltac:(lia) Pos Image File).
  - split.
    + exact (ensure_prefix b sp (sp+16)%nat (dmem req) ptr input Stack ltac:(lia) Loc).
    + exact (ensure_read (dmem req) (sp+16)%nat).
Qed.

Lemma choose_region b sp ptr input :
  2642696+b + 2 * regionSize + amount input <= Z.of_nat sp ->
  Layout b sp ptr input (pick b ptr (amount input)).
Proof.
  intro Space. pose proof (amount_nonneg input).
  unfold Layout, pick. destruct (2642696+b+regionSize <=? U ptr) eqn:Before.
  - apply Z.leb_le in Before. unfold regionSize in *. lia.
  - apply Z.leb_gt in Before. unfold regionSize in *. lia.
Qed.

Lemma map_model f b sp mode input :
  StackRoom b sp -> 2642696+b + 2 * regionSize + amount input <= Z.of_nat sp ->
  FileAt f 1495782 returnAccept ->
  Maps (jointMap b sp (amount input)) f b sp mode input.
Proof.
  intros Stack Room File ptr req Loc
    (_ & _ & _ & _ & _ & _ & _ & Ptr & Pos & _ & _ & _ & Image) _.
  set (base := pick b ptr (amount input)).
  exists (answer req (ensure (dmem req) (sp+8)) (W base)),(site b 1499878),base.
  split.
  - split; [reflexivity|]. cbn [machine]. rewrite Ptr. reflexivity.
  - split.
    + split.
      * exact (ensure_close f b sp req (sp+8)%nat (W base) Stack ltac:(lia) Pos Image File).
      * split.
        -- change (load 8 (ensure (dmem req) (sp+8)) (address (sp+16)) =
            load 8 (dmem req) (address (sp+16))).
           unfold ensure. destruct (load 8 (dmem req) (address (sp+8))); [reflexivity|].
           exact (seed_local sp (sp+8)%nat (sp+16)%nat (dmem req) (W 0)
             (proj2 (proj2 Stack)) ltac:(lia) ltac:(lia) ltac:(lia)).
        -- exact (ensure_read (dmem req) (sp+8)%nat).
    + split; [reflexivity|]. split; [exact (choose_region b sp ptr input Room)|].
      exact (ensure_prefix b sp (sp+8)%nat (dmem req) ptr input Stack ltac:(lia) Loc).
Qed.

Lemma hint_model f b sp input :
  FileAt f 1495782 returnAccept -> Hints (redirect b) f b sp input.
Proof. intros File ptr base _ _. exact (returns_example f b base File). Qed.

End X64MainJointEnd.
Print Assumptions X64MainJointEnd.close_model X64MainJointEnd.map_model
  X64MainJointEnd.hint_model.
