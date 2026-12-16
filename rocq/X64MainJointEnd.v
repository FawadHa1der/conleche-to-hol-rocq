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

Definition mapWith (select : word -> Z) b sp : Body := fun src tgt =>
  let req := machine src in
  let base := select (regs req R15) in
  pc src = site b 2633344 /\
  tgt = State (answer req (ensure (dmem req) (sp+8)) (W base)) (site b 1499878).

Definition jointMap b sp n := mapWith (fun ptr => pick b ptr n) b sp.

(** The general layout witness above works with byte addresses. The
    buffered checker uses two 4 KiB page starts. Round the image end
    first, then round the end of the reserved region and input gap. *)
Definition pageCeil x := ((x + 4095) / 4096) * 4096.
Definition nearPage b := pageCeil (2642696+b).
Definition farPage b n := pageCeil (nearPage b + regionSize + n).
Definition pagePick b ptr n :=
  if nearPage b + regionSize <=? U ptr then nearPage b else farPage b n.
Definition pageMap b sp n := mapWith (fun ptr => pagePick b ptr n) b sp.

Lemma page_bounds x : x <= pageCeil x <= x + 4095.
Proof.
  unfold pageCeil.
  pose proof (Z.div_mod (x+4095) 4096 ltac:(lia)).
  pose proof (Z.mod_pos_bound (x+4095) 4096 ltac:(lia)). lia.
Qed.

Lemma page_aligned x : pageCeil x mod 4096 = 0.
Proof. unfold pageCeil. apply Z.mod_mul. lia. Qed.

Lemma far_bounds b n :
  2642696+b + regionSize + n <= farPage b n <= 2642696+b + regionSize + n + 8190.
Proof.
  pose proof (page_bounds (2642696+b)).
  pose proof (page_bounds (nearPage b + regionSize + n)).
  unfold farPage,nearPage in *. lia.
Qed.

Lemma page_word x : U (W (pageCeil x)) mod 4096 = 0.
Proof.
  rewrite U_W, Z.mod_mod_divide by (exists 4503599627370496; reflexivity).
  apply page_aligned.
Qed.

Lemma page_result b sp n src tgt : pageMap b sp n src tgt ->
  U (regs (machine tgt) RAX) mod 4096 = 0.
Proof.
  intros [_ Event]. subst tgt.
  change (U (W (pagePick b (regs (machine src) R15) n)) mod 4096 = 0).
  unfold pagePick. destruct (nearPage b + regionSize <=? U (regs (machine src) R15));
    apply page_word.
Qed.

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

Lemma map_with (select : word -> Z) f b sp mode input :
  StackRoom b sp -> (forall ptr, Layout b sp ptr input (select ptr)) ->
  FileAt f 1495782 returnAccept ->
  Maps (mapWith select b sp) f b sp mode input.
Proof.
  intros Stack Room File ptr req Loc
    (_ & _ & _ & _ & _ & _ & _ & Ptr & Pos & _ & _ & _ & Image) _.
  set (base := select ptr).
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
    + split; [reflexivity|]. split; [exact (Room ptr)|].
      exact (ensure_prefix b sp (sp+8)%nat (dmem req) ptr input Stack ltac:(lia) Loc).
Qed.

Lemma map_model f b sp mode input :
  StackRoom b sp -> 2642696+b + 2 * regionSize + amount input <= Z.of_nat sp ->
  FileAt f 1495782 returnAccept ->
  Maps (jointMap b sp (amount input)) f b sp mode input.
Proof.
  intros Stack Room File. unfold jointMap.
  apply map_with; [exact Stack|intro ptr; apply choose_region; exact Room|exact File].
Qed.

Lemma choose_page b sp ptr input :
  farPage b (amount input) + regionSize <= Z.of_nat sp ->
  Layout b sp ptr input (pagePick b ptr (amount input)).
Proof.
  intro Space. pose proof (amount_nonneg input).
  assert (Near : 2642696+b <= nearPage b) by exact (proj1 (page_bounds _)).
  assert (Far : nearPage b + regionSize + amount input <= farPage b (amount input))
    by exact (proj1 (page_bounds _)).
  unfold Layout,pagePick. destruct (nearPage b + regionSize <=? U ptr) eqn:Before.
  - apply Z.leb_le in Before. unfold regionSize in *. lia.
  - apply Z.leb_gt in Before. unfold regionSize in *. lia.
Qed.

Lemma page_map_model f b sp mode input :
  StackRoom b sp -> farPage b (amount input) + regionSize <= Z.of_nat sp ->
  FileAt f 1495782 returnAccept ->
  Maps (pageMap b sp (amount input)) f b sp mode input.
Proof.
  intros Stack Room File. unfold pageMap.
  apply map_with; [exact Stack|intro ptr; apply choose_page; exact Room|exact File].
Qed.

Lemma hint_model f b sp input :
  FileAt f 1495782 returnAccept -> Hints (redirect b) f b sp input.
Proof. intros File ptr base _ _. exact (returns_example f b base File). Qed.

End X64MainJointEnd.
