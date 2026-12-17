(** Lift local effect equality through the actual prefix, store and
    sequence semantics. The induction advances the span and reuses
    unread_code and setup_owned_tail after each physical write. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64RegFrame X64FullFrame X64SetupStoreBytes X64SetupStoreSequence
  X64SetupTailBytes X64AlignedPrefix X64GuardNumericBytes X64StoreNumericBytes
  AguaLAbiStores AguaLAbiStoreStep AguaLAbiStoreMemory.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64RegFrame X64FullFrame X64SetupStoreBytes X64SetupStoreSequence
  X64SetupTailBytes X64AlignedPrefix X64GuardNumericBytes X64StoreNumericBytes
  AguaLAbiStores AguaLAbiStoreStep AguaLAbiStoreMemory.
Open Scope nat_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64StoreNumericRun.

Lemma paired_prefix b n Q d p pre v :
  Span b p (prefixBytes pre) -> BytesAt (dmem d) p (prefixBytes pre) -> PrefixMatches pre v ->
  (forall t, RegValue (oneReg RAX) d t (sourceReg (prefixSource pre))
    (setupValueOf (regs d) v) ->
    Paired b n Q (State t (offset p (List.length (prefixBytes pre))))) ->
  Paired b (prefixSteps pre + n) Q (State d p).
Proof.
  intros Range Loaded Match Next. destruct pre as [src|lit|lit]; destruct v as [r|w|a];
    cbn [PrefixMatches] in Match; try contradiction.
  - subst r. cbn [prefixBytes List.length] in Next. rewrite offset_zero in Next.
    apply Next. constructor; [apply rf_refl|reflexivity].
  - eapply paired_load; [exact Range|exact Loaded|]. apply Next. subst w. apply rv_reg.
  - cbn [prefixBytes] in Loaded, Next, Range.
    destruct (span_split _ _ _ _ Range) as [LitRange AddRange].
    destruct (bytes_split _ _ _ _ Loaded) as [Load AddBytes].
    eapply paired_load; [exact LitRange|exact Load|].
    apply paired_add_base; [exact AddRange|exact AddBytes|].
    rewrite offset_add, <- List.length_app. apply Next. apply added_value. exact Match.
Qed.

Lemma fixed_memory p next d a v :
  Fixed (ExecAccess p next (writeMem 8 d a v (fun t => Done (State t next)))).
Proof. unfold writeMem. destruct (load 8 (dmem d) a); exact I. Qed.

Lemma paired_write b n Q d t p src dx off v :
  Span b p (writeBytes src dx) ->
  BytesAt (dmem d) p (writeBytes src dx) -> dispZ dx = Z.of_nat off ->
  RegValue (oneReg RAX) d t (sourceReg src) (setupValueOf (regs d) v) ->
  (exists old, load 8 (dmem d) (setupAddress d off) = Some old) ->
  (forall ready, SetupStored off v d ready ->
    Paired b n Q (State ready (offset p (List.length (writeBytes src dx))))) ->
  Paired b (Datatypes.S n) Q (State t p).
Proof.
  intros Range Loaded Displacement Value Owned Next. pose proof (rv_frame Value) as Frame.
  assert (Here : BytesAt (dmem t) p (writeBytes src dx)).
  { rewrite (rf_memory Frame). exact Loaded. }
  eapply paired_store_step; [|exact Here| |exact (decode_write src dx)| | |].
  - eapply span_first; [exact Range|destruct dx; cbn [writeBytes List.length]; lia].
  - destruct dx; cbn [writeBytes List.length]; lia.
  - eapply numeric_single; [exact Here| |exact (numeric_write p src dx)].
    destruct dx; cbn [writeBytes List.length]; lia.
  - unfold EffectAt. cbn [writeOp interp readOp]. rewrite readReg64. cbn [writeRM].
    apply fixed_memory.
  - cbn [writeOp interp readOp]. rewrite readReg64. cbn [writeRM].
    pose proof (@setup_address_frame d t off Frame) as Address.
    change (addr t (Addr R8 None (Z.of_nat off)) = setupAddress d off) in Address.
    rewrite Displacement, Address, (rv_value Value).
    apply writeMem_wp. rewrite (rf_memory Frame). split; [exact Owned|].
    cbn [All]. apply Next. constructor.
    + constructor.
      * exact (rf_regs Frame).
      * intros q Outside. cbn [dmem setMem]. apply store_word_frame.
        intros j J Equal. apply Outside. exists j. split; assumption.
      * exact (rf_zmms Frame).
    + reflexivity.
Qed.

Theorem paired_group b n Q d p off g v :
  GroupMatches off g v -> Span b p (groupBytes g) -> BytesAt (dmem d) p (groupBytes g) ->
  (exists old, load 8 (dmem d) (setupAddress d off) = Some old) ->
  (forall t, SetupStored off v d t ->
    Paired b n Q (State t (offset p (List.length (groupBytes g))))) ->
  Paired b (groupSteps g + n) Q (State d p).
Proof.
  intros [Disp Match] Range Loaded Owned Next. unfold groupBytes in Loaded, Next, Range.
  destruct (span_split _ _ _ _ Range) as [StartRange WriteRange].
  destruct (bytes_split _ _ _ _ Loaded) as [Start Write].
  unfold groupSteps. rewrite <- Nat.add_assoc.
  eapply paired_prefix; [exact StartRange|exact Start|exact Match|]. intros t Value.
  eapply paired_write; [exact WriteRange|exact Write|exact Disp|exact Value|exact Owned|].
  intros ready Stored. rewrite offset_add, <- List.length_app. apply Next. exact Stored.
Qed.

Theorem paired_sequence b n Q off gs vs d p suffix :
  SequenceMatches off gs vs -> Forall noRax vs ->
  Span b p (sequenceBytes gs) ->
  BytesAt (dmem d) p (sequenceBytes gs ++ suffix) ->
  StoresApart d p off gs suffix -> SetupOwned off vs d ->
  (forall t, SetupStoresResult off vs d t ->
    BytesAt (dmem t) (offset p (List.length (sequenceBytes gs))) suffix ->
    Paired b n Q (State t (offset p (List.length (sequenceBytes gs))))) ->
  Paired b (sequenceSteps gs + n) Q (State d p).
Proof.
  revert off vs d p. induction gs as [|g gs IH];
    intros off vs d p Match Safe Range Loaded Apart Owned Next;
    destruct vs as [|v vs]; cbn [SequenceMatches] in Match; try contradiction.
  - cbn [sequenceBytes List.length] in Next. rewrite offset_zero in Next.
    apply Next; [constructor; reflexivity|exact Loaded].
  - destruct Match as [First Tail]. apply Forall_cons_iff in Safe.
    destruct Safe as [_ TailSafe]. cbn [sequenceBytes] in Loaded, Range.
    destruct (span_split _ _ _ _ Range) as [GroupRange RestRange].
    rewrite <- app_assoc in Loaded.
    destruct (bytes_split _ _ _ _ Loaded) as [GroupCode RestCode].
    cbn [sequenceSteps]. rewrite <- Nat.add_assoc.
    eapply paired_group; [exact First|exact GroupRange|exact GroupCode| |].
    + pose proof (Owned 0 ltac:(cbn [List.length]; lia)) as HeadOwned.
      now rewrite Nat.mul_0_r, Nat.add_0_r in HeadOwned.
    + intros t Stored.
      destruct (unread_code d t p off g gs v suffix Stored Apart RestCode) as [Code Separate].
      eapply IH; [exact Tail|exact TailSafe|exact RestRange|exact Code|exact Separate| |].
      * eapply setup_owned_tail; [exact Owned|exact Stored].
      * intros ready Rest Remains. rewrite offset_add in Remains |- *.
        cbn [sequenceBytes] in Next. rewrite List.length_app in Next.
        apply Next; [exact (stores_cons off v vs d t ready TailSafe Stored Rest)|exact Remains].
Qed.

End X64StoreNumericRun.
