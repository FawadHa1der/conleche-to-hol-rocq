(** A serial entry at the arena below the allocated region.
    Use the actual registers, memory and return word. No replacement
    with a separately built call state is made. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64SetupStoreBytes X64AbiOverlay X64TextImage X64ELFMapping X64ELFMainCall
  X64OutputSteps X64MainLoop X64MainReadBytes X64MainGrowWitness
  X64MainRegionDispatch X64MainJointFrame X64MainStreamFrame
  X64MainRegionFrame X64MainEntryMemory AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiCall AguaLELFMainCall.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64SetupStoreBytes X64AbiOverlay X64TextImage X64ELFMapping X64ELFMainCall
  X64OutputSteps X64MainLoop X64MainReadBytes X64MainGrowWitness
  X64MainRegionDispatch X64MainJointFrame X64MainStreamFrame
  X64MainRegionFrame X64MainEntryMemory AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiCall AguaLELFMainCall.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainBufferedABI.

Definition BufferedABI b sp input pins text entry :=
  BytesAt (dmem entry) (W (1500476+b)) text /\
  TextApart (1500476+b) (List.length text)
    (allocBase b input) allocSize (inputAddr b) (List.length input)
    (pinPointer b) (List.length pins) sp /\
  AbiCall (allocBase b input) allocSize (inputAddr b) (pinPointer b)
    sp input pins (returnPC b) entry.

Local Opaque W U load store allocSize allocBase inputAddr pinPointer install.

Lemma slot_owned m sp target x :
  load 8 m (address sp) = Some (U target) ->
  (sp <= x < sp+8)%nat -> Owned m (address x).
Proof.
  intros Read Range. replace x with (sp+(x-sp))%nat by lia.
  rewrite <- address_offset.
  apply (proj1 (@load_owned 8 m (address sp)) (ex_intro _ _ Read)). lia.
Qed.

Lemma bounds b sp input :
  Reserve b sp input ->
  2642696+b = Z.of_nat (inputAddr b) /\
  (inputAddr b + List.length input <= allocBase b input)%nat /\
  (allocBase b input + allocSize + 24 <= sp)%nat.
Proof.
  intros [(Low & Above & Top) [_ Space]].
  pose proof (input_addr b Low). pose proof (alloc_base b input Low). pose proof alloc_size.
  unfold placed, regionSize, amount in *. lia.
Qed.

Theorem buffered_abi f text pins b value sp mode input old caller tail entry :
  CheckerFile f text -> Z.of_nat (List.length text) = 1132694 ->
  FileAt f 12400 pins -> Z.of_nat (List.length pins) = 1441908 ->
  Reserve b sp input -> Tracks f b value sp input old entry ->
  IssuedSerial b sp mode input caller tail entry ->
  BytesAt (dmem entry) (arena b) input ->
  BufferedABI b sp input pins text entry.
Proof.
  intros Binary Size PinFile PinSize Room Frame
    (_ & (Ptr & Len & Pins & Width & Base & Capacity & _ & Pos & Return) & _) Input.
  pose proof Room as [Stack _]. pose proof Stack as (Low & Above & Top).
  destruct (bounds b sp input Room) as (Arena & Fit & Space).
  pose proof (pin_address b Low) as Pin.
  assert (High : 2642696+b < wordModulus) by lia.
  assert (Embedded : BytesAt (dmem entry) (W (12400+b)) pins).
  { apply (tracked_slice f b value sp input old entry 12400 pins Stack Frame ltac:(lia) ltac:(lia)).
    exact (embedded_pins f text pins b value (background b sp input old)
      Binary PinFile PinSize Low High). }
  rewrite Pos in Return.
  split.
  - apply (tracked_slice f b value sp input old entry 1500476 text Stack Frame ltac:(lia) ltac:(lia)).
    exact (installed_text f text b value (background b sp input old) Binary Size Low High).
  - split.
    + intros x At. unfold AbiAddress in At. rewrite address_value by lia. lia.
    + constructor.
      * constructor.
        -- rewrite (base_word _ _ Low). exact Base.
        -- rewrite (input_word _ Low). exact Ptr.
        -- exact Len.
        -- unfold address. rewrite Pin. exact Pins.
        -- unfold address. rewrite PinSize. exact Width.
      * rewrite size_word. exact Capacity.
      * exact Pos.
      * intros i v Read. rewrite <- address_offset, (input_word _ Low).
        exact (Input i v Read).
      * intros i v Read. rewrite <- address_offset. unfold address. rewrite Pin.
        exact (Embedded i v Read).
      * intros x At. apply (tracked_zero _ _ _ _ _ _ _ _ _ Binary Room Frame). left. exact At.
      * lia.
      * lia.
      * lia.
      * intros x At. lia.
      * intros x At. lia.
      * intros x At. lia.
      * exact Return.
      * intros x At. split; [|lia]. destruct (Nat.lt_ge_cases x sp) as [Before|After].
        -- exists (B 0). apply (tracked_zero _ _ _ _ _ _ _ _ _ Binary Room Frame). right. lia.
        -- exact (slot_owned (dmem entry) sp (returnPC b) x Return ltac:(lia)).
      * lia.
      * lia.
Qed.

End X64MainBufferedABI.
Print Assumptions X64MainBufferedABI.buffered_abi.
