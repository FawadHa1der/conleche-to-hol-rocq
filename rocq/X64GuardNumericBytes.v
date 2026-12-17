(** The 11+6+7 instructions from ca_start through the ca_setup tests.
    Check both the small decoder used by guardRun and the full current
    memory decoder. The equality proved here is of X64.effect, including
    the access wrappers, continuation and concrete branch destination. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64DeclineUnified X64DriverEntryBytes X64DriverModeBytes
  X64SetupGuardBytes X64SetupStoreBytes X64CheckModeBytes X64DecodeChecker
  X64DecodeCheckerPrefix X64SizedImage X64NumericDecode X64NumericExecution
  X64AlignedPrefix AguaLAbiStub.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64DeclineUnified X64DriverEntryBytes X64DriverModeBytes
  X64SetupGuardBytes X64SetupStoreBytes X64CheckModeBytes X64DecodeChecker
  X64DecodeCheckerPrefix X64SizedImage X64NumericDecode X64NumericExecution
  X64AlignedPrefix AguaLAbiStub.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64GuardNumericBytes.

Definition EarlyPC b p :=
  (exists i, (i < 55)%nat /\ p = imagePC b i) \/
  (exists i, (i < 38)%nat /\ p = modePC b i) \/
  (exists i, (i < 39)%nat /\ p = guardPC b i).

Definition Checked b := Aligned (guardExecute b) (EarlyPC b).

Lemma image_offset b i n : offset (imagePC b i) n = imagePC b (i+n).
Proof. unfold offset, imagePC. rewrite U_W, W_add_mod, Nat2Z.inj_add. f_equal. lia. Qed.

Lemma image_relative b i n delta :
  add (offset (imagePC b i) n) (W delta) =
    W (b + startVirtual + Z.of_nat i + Z.of_nat n + delta).
Proof.
  rewrite image_offset. unfold add, imagePC. rewrite !U_W, W_add_mod.
  rewrite (Z.add_comm _ (delta mod wordModulus)), W_add_mod, (Z.add_comm delta), Nat2Z.inj_add. f_equal. lia.
Qed.

Definition Mapped bias (m:memory) (xs:list Z) :=
  forall i, (i < List.length xs)%nat -> m (imagePC bias i) = Some (B (nth i xs 0)).

Lemma mapped_bytes bias m xs :
  Mapped bias m xs -> BytesAt m (imagePC bias 0) (map B xs).
Proof.
  intros Read i x Cell. rewrite image_offset. cbn [Nat.add]. rewrite nth_error_map in Cell.
  destruct (nth_error xs i) as [z|] eqn:At; [|discriminate].
  assert (I : (i < List.length xs)%nat) by (apply nth_error_Some; rewrite At; discriminate).
  rewrite (Read i I), (nth_error_nth xs i 0 At). exact Cell.
Qed.

Definition Piece labels bias xs i n op :=
  decodeAt labels (targetName op) (imagePC bias i)
    (firstn n (skipn i (map B xs))) = Some (op,n).

Definition EffectAt symbols p next op d :=
  ExecAccess p next (interp symbols next op d
    (fun t => Done (State t next)) (fun a t => Done (State t a))).

Lemma numeric_piece symbols bias xs d i n op :
  Mapped bias (dmem d) xs -> (n <= 15)%nat ->
  Piece symbols bias xs i n op ->
  numericExecute (State d (imagePC bias i)) =
    EffectAt symbols (imagePC bias i) (imagePC bias (i+n)) op d.
Proof.
  intros Loaded Width Decode.
  pose proof (subpiece_loaded _ _ _ i n (mapped_bytes bias (dmem d) xs Loaded)) as Bytes.
  rewrite image_offset in Bytes. cbn [Nat.add] in Bytes.
  destruct (current_prefix 15 _ _ _ Bytes
    ltac:(rewrite firstn_length; lia)) as [rest Window].
  unfold Piece in Decode.
  pose proof (proj2 (decodeAt_prefix _ _ _ _ rest _ _ Decode)) as Extend.
  destruct (numeric_decoding _ _ _ _ _ _ Extend) as [Read Target].
  unfold numericExecute. cbn [machine pc].
  rewrite Window, Read, (erase_interp _ _ _ _ _ _ _ _ Target), image_offset.
  reflexivity.
Qed.

Local Opaque numericExecute.
Lemma entry_step b k Q d i n op :
  (i < 55)%nat -> (n <= 15)%nat -> CodeImage b (dmem d) ->
  Piece (driverLabels b) b imageBytes i n op ->
  entryFetch b (dmem d) (imagePC b i) = Some (op,imagePC b (i+n)) ->
  let next := imagePC b (i+n) in
  All (Checked b k Q) (interp (driverLabels b) next op d
    (fun t => Done (State t next)) (fun a t => Done (State t a))) ->
  Checked b (Datatypes.S k) Q (State d (imagePC b i)).
Proof.
  intros I Width Loaded Decode Fetch next More.
  assert (Small : guardExecute b (State d (imagePC b i)) =
    EffectAt (driverLabels b) (imagePC b i) next op d).
  { unfold guardExecute, driverAndMode. cbn [machine pc]. rewrite Fetch.
    unfold execute. cbn [fetch machine pc]. rewrite Fetch. reflexivity. }
  split; [left; exists i; exact (conj I eq_refl)|]. rewrite Small.
  split; [exact (numeric_piece (driverLabels b) b imageBytes d i n op Loaded Width Decode)|exact More].
Qed.

Lemma mode_step b k Q d i n op :
  ModeFits b -> (i < 38)%nat -> (n <= 15)%nat -> ModeImage b (dmem d) ->
  Piece (modeLabels b) (b-174548) modeBytes i n op ->
  modeFetch b (dmem d) (modePC b i) = Some (op,modePC b (i+n)) ->
  let next := modePC b (i+n) in
  All (Checked b k Q) (interp (modeLabels b) next op d
    (fun t => Done (State t next)) (fun a t => Done (State t a))) ->
  Checked b (Datatypes.S k) Q (State d (modePC b i)).
Proof.
  intros Fits I Width Loaded Decode Fetch next More.
  assert (Entry : entryFetch b (dmem d) (modePC b i) = None).
  { unfold entryFetch. rewrite mode_unsigned by assumption.
    assert (Negative : (0 <=? b + 1500514 + Z.of_nat i - (b + startVirtual)) = false).
    { apply Z.leb_gt. unfold startVirtual. lia. }
    rewrite Negative. reflexivity. }
  assert (Small : guardExecute b (State d (modePC b i)) =
    EffectAt (modeLabels b) (modePC b i) next op d).
  { unfold guardExecute, driverAndMode. cbn [machine pc]. rewrite Entry, Fetch.
    unfold execute. cbn [fetch machine pc]. rewrite Fetch. reflexivity. }
  split; [right; left; exists i; exact (conj I eq_refl)|]. rewrite Small.
  split; [exact (numeric_piece (modeLabels b) (b-174548) modeBytes d i n op Loaded Width Decode)|exact More].
Qed.

Lemma head_step b k Q d i n op :
  GuardFits b -> (i < 39)%nat -> (n <= 15)%nat -> GuardImage b (dmem d) ->
  Piece (guardLabels b) (b+436) guardBytes i n op ->
  guardFetch b (dmem d) (guardPC b i) = Some (op,guardPC b (i+n)) ->
  let next := guardPC b (i+n) in
  All (Checked b k Q) (interp (guardLabels b) next op d
    (fun t => Done (State t next)) (fun a t => Done (State t a))) ->
  Checked b (Datatypes.S k) Q (State d (guardPC b i)).
Proof.
  intros Fits I Width Loaded Decode Fetch next More.
  assert (Entry : entryFetch b (dmem d) (guardPC b i) = None).
  { unfold entryFetch. rewrite guard_unsigned by assumption.
    assert (Past : (b + 1675498 + Z.of_nat i - (b + startVirtual) <? 140) = false).
    { apply Z.ltb_ge. unfold startVirtual. lia. }
    rewrite Past, andb_false_r. reflexivity. }
  assert (Mode : modeFetch b (dmem d) (guardPC b i) = None).
  { unfold modeFetch. rewrite guard_unsigned by assumption.
    assert (Past : (b + 1675498 + Z.of_nat i - (b + 1500514) <? 38) = false).
    { apply Z.ltb_ge. lia. }
    rewrite Past, andb_false_r. reflexivity. }
  assert (Small : guardExecute b (State d (guardPC b i)) =
    EffectAt (guardLabels b) (guardPC b i) next op d).
  { unfold guardExecute. cbn [machine pc]. rewrite Entry, Mode.
    unfold execute. cbn [fetch machine pc]. rewrite Fetch. reflexivity. }
  split; [right; right; exists i; exact (conj I eq_refl)|]. rewrite Small.
  split; [exact (numeric_piece (guardLabels b) (b+436) guardBytes d i n op Loaded Width Decode)|exact More].
Qed.

Lemma entry_below b :
  Piece (driverLabels b) b imageBytes 13 2 (JumpIf CB "ca_drv_decline").
Proof.
  change ((if eqb (add (offset (imagePC b 13) 2) (W 110)) (imagePC b 125)
      then Some (JumpIf CB "ca_drv_decline",2%nat) else None) = Some (JumpIf CB "ca_drv_decline",2%nat)).
  assert (Hit : add (offset (imagePC b 13) 2) (W 110) = imagePC b 125).
  { rewrite image_relative. unfold imagePC, startVirtual. f_equal. lia. }
  rewrite Hit, eqb_refl. reflexivity.
Qed.

Lemma entry_call b :
  Piece (driverLabels b) b imageBytes 50 5 (Call "ca_start_a0").
Proof.
  change ((if eqb (add (offset (imagePC b 50) 5) (W (-174603))) (phaseA b)
      then Some (Call "ca_start_a0",5%nat) else None) = Some (Call "ca_start_a0",5%nat)).
  assert (Hit : add (offset (imagePC b 50) 5) (W (-174603)) = phaseA b).
  { rewrite image_relative. unfold phaseA, startVirtual. f_equal. lia. }
  rewrite Hit, eqb_refl. reflexivity.
Qed.

Lemma mode_below b :
  Piece (modeLabels b) (b-174548) modeBytes 13 6 (JumpIf CB "ca_setup").
Proof.
  change ((if eqb (add (offset (imagePC (b-174548) 13) 6) (W 174965)) (setupPC b)
      then Some (JumpIf CB "ca_setup",6%nat) else None) = Some (JumpIf CB "ca_setup",6%nat)).
  assert (Hit : add (offset (imagePC (b-174548) 13) 6) (W 174965) = setupPC b).
  { rewrite image_relative. unfold setupPC, startVirtual. f_equal. lia. }
  rewrite Hit, eqb_refl. reflexivity.
Qed.

Lemma mode_to_setup b :
  Piece (modeLabels b) (b-174548) modeBytes 33 5 (Jump "ca_setup").
Proof.
  change ((if eqb (add (offset (imagePC (b-174548) 33) 5) (W 174946)) (setupPC b)
      then Some (Jump "ca_setup",5%nat) else None) = Some (Jump "ca_setup",5%nat)).
  assert (Hit : add (offset (imagePC (b-174548) 33) 5) (W 174946) = setupPC b).
  { rewrite image_relative. unfold setupPC, startVirtual. f_equal. lia. }
  rewrite Hit, eqb_refl. reflexivity.
Qed.

Lemma guard_below b :
  Piece (guardLabels b) (b+436) guardBytes 13 6 (JumpIf CB abiDeclineLabel).
Proof.
  change ((if eqb (add (offset (imagePC (b+436) 13) 6) (W 87942)) (declinePC b)
      then Some (JumpIf CB abiDeclineLabel,6%nat) else None) = Some (JumpIf CB abiDeclineLabel,6%nat)).
  assert (Hit : add (offset (imagePC (b+436) 13) 6) (W 87942) = declinePC b).
  { rewrite image_relative. unfold declinePC, startVirtual. f_equal. lia. }
  rewrite Hit, eqb_refl. reflexivity.
Qed.

Lemma guard_negative_input b :
  Piece (guardLabels b) (b+436) guardBytes 23 6 (JumpIf CL abiDeclineLabel).
Proof.
  change ((if eqb (add (offset (imagePC (b+436) 23) 6) (W 87932)) (declinePC b)
      then Some (JumpIf CL abiDeclineLabel,6%nat) else None) = Some (JumpIf CL abiDeclineLabel,6%nat)).
  assert (Hit : add (offset (imagePC (b+436) 23) 6) (W 87932) = declinePC b).
  { rewrite image_relative. unfold declinePC, startVirtual. f_equal. lia. }
  rewrite Hit, eqb_refl. reflexivity.
Qed.

Lemma guard_negative_pins b :
  Piece (guardLabels b) (b+436) guardBytes 33 6 (JumpIf CL abiDeclineLabel).
Proof.
  change ((if eqb (add (offset (imagePC (b+436) 33) 6) (W 87922)) (declinePC b)
      then Some (JumpIf CL abiDeclineLabel,6%nat) else None) = Some (JumpIf CL abiDeclineLabel,6%nat)).
  assert (Hit : add (offset (imagePC (b+436) 33) 6) (W 87922) = declinePC b).
  { rewrite image_relative. unfold declinePC, startVirtual. f_equal. lia. }
  rewrite Hit, eqb_refl. reflexivity.
Qed.
End X64GuardNumericBytes.
