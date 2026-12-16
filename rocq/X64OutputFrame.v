(** Frame just the two file intervals that contain C strings, the reason
    displacement table and the caller instructions. The 1,441,908 pin
    bytes in between remain readable by the checker. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership X64CodeOverlay
  X64AbiOverlay X64SetupStoreBytes X64CallHoare X64ELFMapping X64ELFRelocations
  X64ELFMainCall X64MainTail X64PrintGuard X64OutputSteps
  AguaLGenLea AguaLStackFrames AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLBufferCall AguaLELFMainCall.
Import X64Words X64 X64Memory X64MemoryOwnership X64CodeOverlay
  X64AbiOverlay X64SetupStoreBytes X64CallHoare X64ELFMapping X64ELFRelocations
  X64ELFMainCall X64MainTail X64PrintGuard X64OutputSteps
  AguaLGenLea AguaLStackFrames AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLBufferCall AguaLELFMainCall.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64OutputFrame.

Definition selected b q :=
  (U q <? 12400 + b) ||
  ((1454308 + b <=? U q) && (U q <? 2642696 + b)).
Definition extraImage b (m : memory) q := if selected b q then m q else None.
Definition Offsets a p :=
  (((0 <= a < 12400 \/ 1454308 <= a < 1493968) /\ p = a) \/
   (1498064 <= a < 2633170 /\ p = a-4096)).
Definition ImageAt f b m :=
  forall a p, Offsets a p -> m (site b a) = Some (octet f p).

Lemma extra_loaded b m : LoadedImage (extraImage b m) m.
Proof.
  intros q x. unfold extraImage. destruct (selected b q); [trivial|discriminate].
Qed.

Local Opaque pinPointer.
Lemma extra_apart b m base size ip ni np sp :
  0 <= b -> 2642696 + b <= Z.of_nat base -> Z.of_nat np = 1441908 ->
  (base + size <= ip)%nat -> (ip+ni+24 <= sp)%nat -> Z.of_nat (sp+8) < wordModulus ->
  AbiImageApart (extraImage b m) base size ip ni (pinPointer b) np sp.
Proof.
  intros Low Image Size Region Input Top x Addr. pose proof (pin_address b Low) as Pin.
  unfold AbiAddress in Addr. unfold extraImage. destruct (selected b (address x)) eqn:Hit;
    [|reflexivity].
  unfold selected in Hit. rewrite address_value in Hit by lia.
  rewrite Bool.orb_true_iff, Bool.andb_true_iff, !Z.ltb_lt, Z.leb_le in Hit. lia.
Qed.

Lemma site_value b a : 0 <= b -> 2642696+b < wordModulus ->
  0 <= a < 2642696 -> U (site b a) = a+b.
Proof. intros Low High Range. unfold site. rewrite U_W, Z.mod_small by lia. reflexivity. Qed.

Lemma retain f b original m :
  0 <= b -> 2642696+b < wordModulus ->
  ImageAt f b original -> LoadedImage (extraImage b original) m -> ImageAt f b m.
Proof.
  intros Low High Image Loaded a p Range. apply Loaded. unfold extraImage.
  assert (Hit : selected b (site b a) = true).
  { unfold selected. rewrite site_value by (unfold Offsets in Range; lia).
    rewrite Bool.orb_true_iff, Bool.andb_true_iff, !Z.ltb_lt, Z.leb_le.
    unfold Offsets in Range. lia. }
  rewrite Hit. exact (Image a p Range).
Qed.

Lemma keep_store f b m sp v :
  0 <= b -> 2642696 + b <= Z.of_nat sp -> Z.of_nat (sp+8) < wordModulus ->
  ImageAt f b m -> ImageAt f b (store 8 m (address sp) v).
Proof.
  intros Low High Fit Image a p Range. rewrite store_outside; [exact (Image a p Range)|].
  intros i I Eq. rewrite address_offset in Eq. apply (f_equal U) in Eq.
  unfold Offsets in Range. rewrite site_value, address_value in Eq by lia. lia.
Qed.

Lemma image_initial f text b value base size ip sp input d :
  CheckerFile f text -> 0 <= b -> 2642696 + b <= Z.of_nat sp -> Z.of_nat (sp+8) < wordModulus ->
  let before := prior f b value base size ip sp input d in
  ImageAt f b (dmem (callState before (returnPC b))).
Proof.
  intros FileOK Low High Fit before.
  assert (Stored : dmem (callState before (returnPC b)) =
      store 8 (dmem before) (address sp) (U (returnPC b))).
  { unfold before, callState. rewrite call_slot. reflexivity. }
  rewrite Stored. apply keep_store; [exact Low|exact High|exact Fit|].
  intros a p Range.
  change (install f b value (putBuffer ip input (blank base size sp (dmem d)))
    (site b a) = Some (octet f p)).
  rewrite (installed _ _ _ _ _ _ FileOK), site_value by (unfold Offsets in Range; lia).
  replace (a+b-b) with a by lia. rewrite relocate_outside.
  - destruct Range as [[Ro ->]|[Ex ->]].
    + apply read_only_mapping. lia.
    + apply executable_mapping. lia.
  - intros slot Member. pose proof (checker_relocations slot Member). unfold Offsets in Range. lia.
Qed.

Lemma to_bytes f b m a p xs :
  ImageAt f b m -> FileAt f p xs ->
  (forall i, (i < List.length xs)%nat -> Offsets (a+Z.of_nat i) (p+Z.of_nat i)) ->
  BytesAt m (site b a) xs.
Proof.
  intros Image [_ [_ File]] Where i x Read.
  assert (Bound : (i < List.length xs)%nat).
  { apply nth_error_Some. rewrite Read. discriminate. }
  rewrite (advance b a i _ eq_refl), (Image _ _ (Where i Bound)), (File _ _ Read). reflexivity.
Qed.

Lemma branch_frame f b sp d out :
  0 <= b -> 2642696 + b <= Z.of_nat sp -> Z.of_nat (sp+384) < wordModulus ->
  regs d RSP = address (sp+384) -> Saves (dmem d) sp ->
  ImageAt f b (dmem d) -> dmem out = dmem (saved d) ->
  regs out RSP = address (sp+376) ->
  ImageAt f b (dmem out) /\ (exists v, load 8 (dmem out) (callSP out) = Some v).
Proof.
  intros Low High Fit SP Save Image Mem Out.
  rewrite Mem. unfold saved. cbn [dmem setReg setMem]. rewrite (saved_address sp d SP).
  split.
  - apply keep_store; [lia|lia|lia|exact Image].
  - assert (Slot : callSP out = address (sp+368)).
    { unfold callSP. rewrite Out.
      replace (address (sp+376)) with (add (address (sp+368)) (W 8)).
      - apply add_sub_restore.
      - unfold address. rewrite W_add_W. apply (f_equal W). lia. }
    rewrite Slot. apply load_owned. intros i I. rewrite address_offset.
    apply store_ownership. apply Save. lia.
Qed.

End X64OutputFrame.
Print Assumptions X64OutputFrame.image_initial X64OutputFrame.branch_frame.
