(** Lift the actual MOV/ADD/store encodings to consecutive ABI writes.
    The suffix is arbitrary loaded code following the sequence. Every
    store preserves the bytes needed by later fetches and the suffix.
    Instantiation on all pinned groups still requires their byte image
    and a checked comparison with the actual table's abiVals. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64FullFrame
  AguaLAbiStores AguaLAbiStoreStep AguaLAbiStoreMemory X64SetupStoreBytes.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64FullFrame
  AguaLAbiStores AguaLAbiStoreStep AguaLAbiStoreMemory X64SetupStoreBytes.
Open Scope nat_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64SetupStoreSequence.

Fixpoint sequenceBytes (gs : list StoreGroup) : list byte :=
  match gs with [] => [] | g :: rest => groupBytes g ++ sequenceBytes rest end.
Fixpoint sequenceSteps (gs : list StoreGroup) : nat :=
  match gs with [] => 0 | g :: rest => groupSteps g + sequenceSteps rest end.
Fixpoint SequenceMatches off (gs : list StoreGroup) (vs : list setupValue) : Prop :=
  match gs, vs with
  | [], [] => True
  | g :: rest, v :: tail => GroupMatches off g v /\ SequenceMatches (off + 8) rest tail
  | _, _ => False
  end.
Definition StoresApart d p off gs suffix :=
  forall i j k, i < List.length gs -> j < 8 ->
    k < List.length (sequenceBytes gs ++ suffix) ->
    offset p k <> offset (setupAddress d (off + 8 * i)) j.

Lemma unread_code d t p off g gs v suffix :
  SetupStored off v d t -> StoresApart d p off (g :: gs) suffix ->
  BytesAt (dmem d) (offset p (List.length (groupBytes g))) (sequenceBytes gs ++ suffix) ->
  BytesAt (dmem t) (offset p (List.length (groupBytes g))) (sequenceBytes gs ++ suffix) /\
  StoresApart t (offset p (List.length (groupBytes g))) (off + 8) gs suffix.
Proof.
  intros Stored Apart Loaded.
  assert (Away : forall i j k, i < Datatypes.S (List.length gs) -> j < 8 ->
    k < List.length (sequenceBytes gs ++ suffix) ->
    offset (offset p (List.length (groupBytes g))) k <>
      offset (setupAddress d (off + 8 * i)) j).
  { intros i j k I J K. rewrite offset_add. apply Apart; [exact I|exact J|].
    cbn [sequenceBytes]. rewrite <- app_assoc, List.length_app. lia. }
  split.
  - intros k x Cell. rewrite (setup_store_memory Stored), store_word_frame.
    + apply Loaded. exact Cell.
    + intros j J. assert (K : k < List.length (sequenceBytes gs ++ suffix)).
      { apply nth_error_Some. rewrite Cell. discriminate. }
      pose proof (Away 0 j k ltac:(lia) J K) as Safe.
      now rewrite Nat.mul_0_r, Nat.add_0_r in Safe.
  - intros i j k I J K. unfold setupAddress.
    rewrite (full_regs (setup_store_frame Stored) R8) by discriminate.
    replace (off + 8 + 8 * i) with (off + 8 * Datatypes.S i) by lia.
    exact (Away (Datatypes.S i) j k ltac:(lia) J K).
Qed.

Lemma stores_cons off v vs d t u : Forall noRax vs ->
  SetupStored off v d t -> SetupStoresResult (off + 8) vs t u ->
  SetupStoresResult off (v :: vs) d u.
Proof.
  intros Safe Head Tail. pose proof (setup_store_frame Head) as Frame.
  constructor.
  - intros r Other. rewrite (setup_stores_regs Tail Other). exact (full_regs Frame r Other).
  - rewrite (setup_stores_zmms Tail). exact (full_zmms Frame).
  - rewrite (setup_stores_memory Tail).
    rewrite (@setup_memory_registers (regs t) (regs d) (off + 8) vs (dmem t)).
    + rewrite (setup_store_memory Head). reflexivity.
    + intros r Other. exact (full_regs Frame r Other).
    + exact Safe.
Qed.

Theorem actual_store_sequence n Q off gs vs d p suffix :
  SequenceMatches off gs vs -> Forall noRax vs ->
  BytesAt (dmem d) p (sequenceBytes gs ++ suffix) ->
  StoresApart d p off gs suffix -> SetupOwned off vs d ->
  (forall t, SetupStoresResult off vs d t ->
    BytesAt (dmem t) (offset p (List.length (sequenceBytes gs))) suffix ->
    storeRun n Q (State t (offset p (List.length (sequenceBytes gs))))) ->
  storeRun (sequenceSteps gs + n) Q (State d p).
Proof.
  revert off vs d p. induction gs as [|g gs IH];
    intros off vs d p Match Safe Loaded Apart Owned Next;
    destruct vs as [|v vs]; cbn [SequenceMatches] in Match; try contradiction.
  - cbn [sequenceBytes List.length] in Next. rewrite offset_zero in Next.
    apply Next; [constructor; reflexivity|exact Loaded].
  - destruct Match as [First Tail]. apply Forall_cons_iff in Safe.
    destruct Safe as [_ TailSafe]. cbn [sequenceBytes] in Loaded.
    rewrite <- app_assoc in Loaded.
    destruct (bytes_split _ _ _ _ Loaded) as [GroupCode RestCode].
    cbn [sequenceSteps]. rewrite <- Nat.add_assoc.
    eapply actual_store_group; [exact First|exact GroupCode| |].
    + pose proof (Owned 0 ltac:(cbn [List.length]; lia)) as HeadOwned.
      now rewrite Nat.mul_0_r, Nat.add_0_r in HeadOwned.
    + intros t Stored.
      destruct (unread_code d t p off g gs v suffix Stored Apart RestCode) as [Code Separate].
      eapply IH; [exact Tail|exact TailSafe|exact Code|exact Separate| |].
      * eapply setup_owned_tail; [exact Owned|exact Stored].
      * intros ready Rest Remains. rewrite offset_add in Remains |- *.
        cbn [sequenceBytes] in Next. rewrite List.length_app in Next.
        apply Next; [exact (stores_cons off v vs d t ready TailSafe Stored Rest)|exact Remains].
Qed.

(** The same postcondition as the symbolic ABI store proof, now with
    an exact byte-addressed successor, dynamic step count and code frame. *)
Theorem actual_abi_store_sequence table gs d p suffix :
  SequenceMatches 0 gs (abiVals table) ->
  BytesAt (dmem d) p (sequenceBytes gs ++ suffix) ->
  StoresApart d p 0 gs suffix -> SetupOwned 0 (abiVals table) d ->
  storeRun (sequenceSteps gs)
    (fun s => pc s = offset p (List.length (sequenceBytes gs)) /\
      SetupStoresResult 0 (abiVals table) d (machine s) /\
      BytesAt (dmem (machine s)) (pc s) suffix)
    (State d p).
Proof.
  intros Match Loaded Apart Owned. rewrite <- (Nat.add_0_r (sequenceSteps gs)).
  eapply actual_store_sequence; [exact Match|apply abi_values_no_rax|exact Loaded|
    exact Apart|exact Owned|].
  intros ready Stores Code. split; [reflexivity|]. split; [exact Stores|exact Code].
Qed.
Print Assumptions actual_store_sequence.
Print Assumptions actual_abi_store_sequence.
End X64SetupStoreSequence.
