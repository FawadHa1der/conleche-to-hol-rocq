(** After the comparison, the workspace copy and all four successful
    traversals preserve the live level cache, its epoch and the pin
    for zero. The comparison itself may update the cache. In either
    branch it supplies provenance for its actual accepted key. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import AguaLPendingInvariantFrames
  X64Words AguaL AguaLArenaMemory
  AguaLArenaMemoLayout AguaLArenaMemoFindFunction
  AguaLArenaNameLevelInvariant AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
  AguaLProtectedArray AguaLEnvPromoteCv AguaLAllocationFrame AguaLHoistFrame
  AguaLPendingPinFrame AguaLPendingCoreCalls AguaLPendingValueCalls
  AguaLPendingGuardGraphs AguaLPendingGuardWrites AguaLPendingGuardReachable
  AguaLPendingGuardLevels AguaLPendingLevelMemo AguaLPendingGuardOrigin
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory
  AguaLArenaMemoLayout AguaLArenaMemoFindFunction
  AguaLArenaNameLevelInvariant AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
  AguaLProtectedArray AguaLEnvPromoteCv AguaLAllocationFrame AguaLHoistFrame
  AguaLPendingCoreCalls AguaLPendingValueCalls AguaLPendingGuardWrites
  AguaLPendingGuardReachable AguaLPendingLevelMemo AguaLPendingGuardOrigin.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingGuardEpoch.

Lemma protected_epoch : changed (W 116) = false.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run U W add levelView physicalLevelView.

Lemma pin_step k name args m replies t :
  AguaLPendingPinFrame.safe name = true ->
  run AguaCheckerSourceProgram k name args m = Ok (replies,t) ->
  pinned t = pinned m.
Proof.
  intros Safe Call.
  assert (Same : words t (tier0 128) = words m (tier0 128)).
  { exact (call_array_preserved 128 AguaLPendingPinFrame.safe AguaCheckerSourceProgram
      k name args _ _ _ (array_program_closed _ _ _ AguaLPendingPinFrame.checked)
      Safe (from_run _ _ _ _ _ _ Call) (tier0 128) eq_refl). }
  unfold pinned,readWord. rewrite Same. reflexivity.
Qed.

Lemma pin_guard k v g body x m next :
  Guards k v g body x m next -> pinned next = pinned m.
Proof.
  intros (pins & ready & reply & compared & checkedWords & Pin & Equal & Two & Call).
  rewrite (pin_step k "install_value_guards" _ _ _ _ eq_refl Call),
    (pin_step k "lvl_eq_c" _ _ _ _ eq_refl Equal),
    (pin_step k "pin_word" _ _ _ _ eq_refl Pin). reflexivity.
Qed.

Lemma known names levels m x u k compared :
  NameLevelInvariant names levels m -> PhysicalLevel m x u ->
  physicalLevelView m (pinned m) = Some NodeZero ->
  Entries m names levels (pinned m) ->
  AguaLPendingLevelMemo.Trace k x (pinned m) m compared ->
  Origin names levels x (pinned m).
Proof.
  intros State Input Zero Valid (n & slot & steps & _ & [Found|Fresh]).
  - destruct Found as (Probe & (_ & _ & _ & Cell) & _).
    exact (Valid _ _ _ Probe Cell).
  - exact (fresh _ _ _ _ _ _ _ _ State Input Zero (proj2 Fresh)).
Qed.

Lemma unchanged compared loaded next :
  AllocationFrame compared loaded -> Frame loaded next ->
  words next (tier0 105) = words compared (tier0 105) /\
  readWord next (tier0 1) (W 116) = readWord compared (tier0 1) (W 116) /\
  pinned next = pinned compared.
Proof.
  intros Alloc Traversals. split.
  - rewrite (AguaLPendingGuardGraphs.array _ _ Traversals (tier0 105) eq_refl).
    apply (allocation_arrays _ _ Alloc); discriminate.
  - split.
    + rewrite (proj2 Traversals (W 116) protected_epoch).
      apply (allocation_controls _ _ Alloc). intro Equal.
      apply (f_equal U) in Equal. rewrite !U_W in Equal. discriminate.
    + unfold pinned,readWord.
      rewrite (AguaLPendingGuardGraphs.array _ _ Traversals (tier0 128) eq_refl),
        (allocation_arrays _ _ Alloc (tier0 128) ltac:(discriminate) ltac:(discriminate)).
      reflexivity.
Qed.

Theorem entries names levels compared loaded next :
  AllocationFrame compared loaded -> Frame loaded next ->
  Entries compared names levels (pinned compared) ->
  Entries next names levels (pinned next).
Proof.
  intros Alloc Traversals Valid.
  destruct (unchanged _ _ _ Alloc Traversals) as (Table & Control & Pin).
  assert (Stamp : memoStamp schema next = memoStamp schema compared).
  { unfold memoStamp. cbn [schema memoControl]. rewrite Control. reflexivity. }
  rewrite Pin. intros x slot steps Probe Cell. apply (Valid x slot steps).
  - unfold memoFindModel,memoBase,memoCount in Probe.
    rewrite Stamp in Probe. unfold readWord,len64 in Probe.
    cbn [schema memoArray] in Probe. rewrite Table in Probe. exact Probe.
  - unfold memoValue,readWord in Cell. cbn [schema memoArray] in Cell.
    rewrite Table in Cell. exact Cell.
Qed.

Theorem traversals names levels group v n off len compared loaded bounded tested valid next :
  AllocationFrame compared loaded ->
  Chain group v n off len loaded bounded tested valid next ->
  NameLevelInvariant names levels compared ->
  Entries compared names levels (pinned compared) ->
  NameLevelInvariant names levels next /\ Entries next names levels (pinned next).
Proof.
  intros Alloc (A & B & C & D) State Valid.
  pose proof (AguaLPendingGuardWrites.traversals _ _ _ _ _ _ _ _ _ _ A B C D) as F.
  split.
  - exact (AguaLPendingGuardGraphs.shared _ _ _ _ F
      (AguaLPendingInvariantFrames.hoist _ _ _ _ (allocation_hoist _ _ Alloc) State)).
  - exact (entries _ _ _ _ _ Alloc F Valid).
Qed.
End AguaLPendingGuardEpoch.
Print Assumptions
  AguaLPendingGuardEpoch.pin_step
  AguaLPendingGuardEpoch.pin_guard
  AguaLPendingGuardEpoch.known
  AguaLPendingGuardEpoch.unchanged
  AguaLPendingGuardEpoch.entries
  AguaLPendingGuardEpoch.traversals.
