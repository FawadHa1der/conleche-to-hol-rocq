(** Preserve the executable, PLT and GOT for the actual
    buffer-before-region layout. This geometry is disjoint from
    the loaded file's protected bytes. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes X64AbiOverlay X64TextImage
  X64ELFMapping X64ELFMainCall X64OutputSteps X64OutputFrame X64MainTail
  X64Resident X64MainReturnFrame X64MainJointFrame X64MainEntryMemory
  X64MainStreamFrame X64MainStreamUpper X64MainBufferedABI
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLELFMainCall AguaLELFCallerStack.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64AbiOverlay X64TextImage
  X64ELFMapping X64ELFMainCall X64OutputSteps X64OutputFrame X64MainTail
  X64Resident X64MainReturnFrame X64MainJointFrame X64MainEntryMemory
  X64MainStreamFrame X64MainStreamUpper X64MainBufferedABI
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLELFMainCall AguaLELFCallerStack.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainBufferedImage.

Local Opaque W U install allocBase allocSize inputAddr pinPointer.

Lemma tracked_site f b value sp input old entry a :
  StackRoom b sp -> Tracks f b value sp input old entry ->
  0 <= a < 2642696 ->
  dmem entry (site b a) = origin f b value sp input old (site b a).
Proof.
  intros (Low & Above & Top) Frame Range.
  set (x := Z.to_nat (a+b)).
  assert (Pos : Z.of_nat x = a+b) by (unfold x; rewrite Z2Nat.id by lia; reflexivity).
  assert (Addr : site b a = address x) by (unfold site,address; now rewrite Pos).
  rewrite Addr. apply Frame. unfold OutsideInput. lia.
Qed.

Lemma entry_images f text b value sp input old entry :
  CheckerFile f text -> StackRoom b sp -> Tracks f b value sp input old entry ->
  ImageAt f b (dmem entry) /\
  Resident b (origin f b value sp input old) (dmem entry).
Proof.
  intros Binary Stack Frame.
  split.
  - intros a p Range. rewrite (tracked_site f b value sp input old entry a Stack Frame) by (unfold Offsets in Range; lia).
    exact (origin_image f text b value sp input old Binary Stack a p Range).
  - intros a v Range Read. rewrite (tracked_site f b value sp input old entry a Stack Frame) by lia. exact Read.
Qed.

Lemma buffered_extra b sp input (pins : list byte) m :
  Reserve b sp input -> Z.of_nat (List.length pins) = 1441908 ->
  AbiImageApart (extraImage b m) (allocBase b input) allocSize
    (inputAddr b) (List.length input) (pinPointer b) (List.length pins) sp.
Proof.
  intros Room Size x At. destruct (bounds _ _ _ Room) as (Base & Fit & Space).
  destruct Room as [(Low & Above & Top) _]. pose proof (pin_address b Low).
  unfold AbiAddress in At. unfold extraImage. destruct (selected b (address x)) eqn:E;
    [|reflexivity].
  unfold selected in E. rewrite address_value in E by lia.
  rewrite Bool.orb_true_iff, Bool.andb_true_iff, !Z.ltb_lt, Z.leb_le in E. lia.
Qed.

Lemma buffered_higher b sp input (pins : list byte) m :
  Reserve b sp input -> Z.of_nat (List.length pins) = 1441908 ->
  AbiImageApart (higher sp m) (allocBase b input) allocSize
    (inputAddr b) (List.length input) (pinPointer b) (List.length pins) sp.
Proof.
  intros Room Size. destruct (bounds _ _ _ Room) as (Base & Fit & Space).
  destruct Room as [(Low & Above & Top) _]. pose proof (pin_address b Low).
  apply higher_apart; lia.
Qed.

Lemma buffered_separation b sp input (pins : list byte) rs :
  Reserve b sp input -> Z.of_nat (List.length pins) = 1441908 ->
  TextApart (Z.of_nat (sp+336)) (List.length (savedWords rs))
    (allocBase b input) allocSize (inputAddr b) (List.length input)
    (pinPointer b) (List.length pins) sp.
Proof.
  intros Room Size x At. destruct (bounds _ _ _ Room) as (Base & Fit & Space).
  destruct Room as [(Low & Above & Top) _]. pose proof (pin_address b Low).
  unfold AbiAddress in At. left. rewrite address_value by lia. lia.
Qed.

Lemma image_saves m sp rs :
  BytesAt m (address (sp+336)) (savedWords rs) -> Saves m sp.
Proof.
  intros Bytes k Range. pose proof (saved_size rs) as Size.
  destruct (nth_error (savedWords rs) (k-(sp+336))) as [v|] eqn:Read.
  - exists v. specialize (Bytes _ _ Read). rewrite address_offset in Bytes.
    replace (sp+336+(k-(sp+336)))%nat with k in Bytes by lia. exact Bytes.
  - apply nth_error_None in Read. lia.
Qed.

End X64MainBufferedImage.
Print Assumptions X64MainBufferedImage.entry_images X64MainBufferedImage.buffered_extra
  X64MainBufferedImage.buffered_higher X64MainBufferedImage.buffered_separation.
