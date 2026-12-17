(** Checked reads before nstr_find and nstr_push. Only word 34 of the
    control array was changed by nanon_push, and only word 0 by the
    reader's arena commit. The string slots were never presized. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArrayWrites AguaLBceState
  AguaLArenaMemory AguaLAbiBinaryValues AguaLCheckLoadedPresize
  AguaLCheckLoadedNanonFind AguaLCheckLoadedNanonPush AguaCheckerTable
  X64NanonPushReads X64RomCopyPrepSource X64RomCommitSource.
Import ListNotations X64Words AguaL AguaLArrayWrites AguaLBceState
  AguaLArenaMemory AguaLAbiBinaryValues AguaLCheckLoadedPresize
  AguaLCheckLoadedNanonFind AguaLCheckLoadedNanonPush
  X64NanonPushReads X64RomCopyPrepSource X64RomCommitSource.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64NstrReads.

Lemma nstr_room :
  3 < abiSizeZ checkerTable (tier0 35) /\ 7 < abiSizeZ checkerTable (tier0 36).
Proof. split; vm_compute; reflexivity. Qed.

Local Opaque presized checkerTable.
Lemma advanced_size input pins a :
  Z.of_nat (List.length (words (advancedHeap input pins) (tier0 a))) =
    abiSizeZ checkerTable (tier0 a).
Proof.
  unfold advancedHeap, copiedEq, copiedE, nanonPushed.
  rewrite !size_set64. apply word_size.
Qed.

Lemma skip_control m i v j : X64Words.eqb i j = false ->
  ld64 (set64 m (tier0 1) i v) (tier0 1) j = ld64 m (tier0 1) j.
Proof.
  intro Diff.
  change (checked (getZ (setZ (words m (tier0 1)) (U i) v) (U j)) =
    checked (getZ (words m (tier0 1)) (U j))).
  rewrite !getZ_word. rewrite setZ_nonnegative by exact (proj1 (U_range i)).
  rewrite nth_setAt, word_index_eq, Diff. reflexivity.
Qed.

Lemma control_zero input pins i :
  X64Words.eqb (W 0) i = false -> X64Words.eqb (W 34) i = false ->
  U i < 256 ->
  ld64 (advancedHeap input pins) (tier0 1) i = Ok (W 0).
Proof.
  intros Cursor Nanon Fit.
  change (ld64 (set64 (set64 (presized input pins) (tier0 1) (W 34) (W 1))
    (tier0 1) (W 0) (W 2)) (tier0 1) i = Ok (W 0)).
  rewrite skip_control by exact Cursor. rewrite skip_control by exact Nanon.
  apply presized_zero_read.
  - cbn [In]. unfold tier0. intuition discriminate.
  - rewrite (proj2 nanon_sizes). exact Fit.
Qed.

Lemma slot_zero input pins i : U i < 8 ->
  ld64 (advancedHeap input pins) (tier0 36) i = Ok (W 0).
Proof.
  intro Fit.
  change (ld64 (presized input pins) (tier0 36) i = Ok (W 0)).
  apply presized_zero_read.
  - cbn [In]. unfold tier0. intuition discriminate.
  - pose proof (proj2 nstr_room). lia.
Qed.

Local Opaque advancedHeap.
Lemma find_reads input pins :
  let m := advancedHeap input pins in
  ld64 m (tier0 36) (W 0) = Ok (W 0) /\
  ld64 m (tier0 36) (W 1) = Ok (W 0) /\
  ld64 m (tier0 1) (W 62) = Ok (W 0) /\
  ld64 m (tier0 36) (W 6) = Ok (W 0).
Proof.
  cbn zeta. split; [|split; [|split]].
  - apply slot_zero. reflexivity.
  - apply slot_zero. reflexivity.
  - apply control_zero; reflexivity.
  - apply slot_zero. reflexivity.
Qed.

Lemma scratch_closed input pins :
  ld64 (advancedHeap input pins) (tier0 1) (W 1) = Ok (W 0).
Proof. apply control_zero; reflexivity. Qed.
Lemma count_zero input pins :
  ld64 (advancedHeap input pins) (tier0 1) (W 36) = Ok (W 0).
Proof. apply control_zero; reflexivity. Qed.
End X64NstrReads.
Print Assumptions X64NstrReads.advanced_size.
Print Assumptions X64NstrReads.find_reads.
Print Assumptions X64NstrReads.scratch_closed.
Print Assumptions X64NstrReads.count_zero.
