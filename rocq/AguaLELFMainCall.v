(** The checker call in main places its pin pointer inside the ELF
    read-only segment. The input, region and caller window are external.
    Construct this placement directly and use the five-byte CALL to
    create the return slot. No separate pin allocation is necessary. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership X64CallHoare
  X64SetupStoreBytes X64ExecutionBound X64NumericExecution X64AbiOverlay X64TextImage
  X64ELFMapping X64ELFCall X64ELFMainCall AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiCall AguaLBufferCall AguaLStackFrames.
Import X64Words X64 X64Memory X64MemoryOwnership X64CallHoare
  X64SetupStoreBytes X64ExecutionBound X64NumericExecution X64AbiOverlay X64TextImage
  X64ELFMapping X64ELFCall X64ELFMainCall AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiCall AguaLBufferCall AguaLStackFrames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFMainCall.

Definition pinPointer bias := Z.to_nat (12400 + bias).

(** sp is the address where the CALL will store the return word. *)
Definition prior f bias value base size ip sp input d :=
  mapped f bias value
    (Data (fun r => match r with
      | RDI => address ip | RSI => address (List.length input)
      | RDX => address (pinPointer bias) | RCX => W 1441908
      | R8 => address base | R9 => address size
      | RSP => add (address sp) (W 8)
      | _ => regs d r
      end) (status d)
      (putBuffer ip input (blank base size sp (dmem d))) (zmms d)).

Lemma pin_address bias : 0 <= bias -> Z.of_nat (pinPointer bias) = 12400 + bias.
Proof. intro Low. unfold pinPointer. rewrite Z2Nat.id by lia. reflexivity. Qed.

Lemma call_slot f bias value base size ip sp input d :
  callSP (prior f bias value base size ip sp input d) = address sp.
Proof.
  change (sub (add (address sp) (W 8)) (W 8) = address sp).
  apply add_sub_restore.
Qed.

Local Opaque pinPointer.

(** Only the external addresses use the lemma for memory outside
    the mapped image. The pin buffer is supplied by the mapping. *)
Lemma external_byte f text bias value base size ip sp input d x :
  CheckerFile f text -> 2642696 + bias <= Z.of_nat x -> Z.of_nat x < wordModulus ->
  dmem (prior f bias value base size ip sp input d) (address x) =
    putBuffer ip input (blank base size sp (dmem d)) (address x).
Proof.
  intros FileOK Outside Fit. unfold prior, mapped. cbn [setMem dmem].
  apply (installed_outside _ _ _ _ _ _ FileOK). right.
  rewrite address_value by exact Fit. exact Outside.
Qed.

Lemma frame_text sp ret m bias text :
  0 <= bias -> 2642696 + bias <= Z.of_nat sp ->
  Z.of_nat (sp + 8) < wordModulus -> Z.of_nat (List.length text) = 1132694 ->
  BytesAt m (W (1500476 + bias)) text ->
  BytesAt (store 8 m (address sp) (U ret)) (W (1500476 + bias)) text.
Proof.
  intros Low Above Fit Size Code i b Read.
  assert (Bound : (i < List.length text)%nat).
  { apply nth_error_Some. rewrite Read. discriminate. }
  rewrite store_word_frame; [exact (Code i b Read)|].
  intros j J Eq. rewrite address_offset in Eq. apply (f_equal U) in Eq.
  rewrite address_value in Eq by lia.
  unfold offset in Eq. rewrite (U_W (1500476 + bias)), W_add_mod in Eq.
  rewrite U_W, Z.mod_small in Eq by lia. lia.
Qed.

Record MainFile f text pins : Prop := {
  binary : CheckerFile f text;
  code_size : Z.of_nat (List.length text) = 1132694;
  default_call : FileAt f 1494948 mainCall;
  pin_data : FileAt f 12400 pins;
  pin_size : Z.of_nat (List.length pins) = 1441908
}.

Record Ready bias base size ip sp input pins (text : list byte) d : Prop := {
  next_step : forall bits, choose (numericExecute (State d (callPC bias))) bits =
    Some (State (callState d (returnPC bias)) (startPC bias),bits);
  loaded_text : BytesAt (dmem (callState d (returnPC bias))) (W (1500476 + bias)) text;
  separated_text : TextApart (1500476 + bias) (List.length text)
    base size ip (List.length input) (pinPointer bias) (List.length pins) sp;
  entry_call : AbiCall base size ip (pinPointer bias) sp input pins (returnPC bias)
    (callState d (returnPC bias))
}.

Theorem prepare f text pins bias value base size ip sp input d :
  MainFile f text pins -> 0 <= bias -> 2642696 + bias <= Z.of_nat base ->
  (base + size <= ip)%nat -> (ip + List.length input + 24 <= sp)%nat ->
  Z.of_nat (sp + 8) < wordModulus ->
  Ready bias base size ip sp input pins text (prior f bias value base size ip sp input d).
Proof.
  intros [FileOK Size Code DataPins Length] Low Image Region Input Top.
  assert (High : 2642696 + bias < wordModulus) by lia.
  pose proof (pin_address bias Low) as Pin.
  set (before := prior f bias value base size ip sp input d).
  assert (Slot : callSP before = address sp) by apply call_slot.
  assert (External : forall x, (base <= x < sp + 8)%nat ->
    dmem before (address x) = putBuffer ip input (blank base size sp (dmem d)) (address x)).
  { intros x Range. apply (external_byte _ _ _ _ _ _ _ _ _ _ _ FileOK); lia. }
  assert (Caller : forall x, (sp-24 <= x < sp+8)%nat -> Owned (dmem before) (address x)).
  { intros x Range. exists (B 0). rewrite External by lia. rewrite buffer_outside by lia.
    apply blank_byte; lia. }
  assert (Store : dmem (callState before (returnPC bias)) =
    store 8 (dmem before) (address sp) (U (returnPC bias))).
  { unfold callState. rewrite Slot. reflexivity. }
  constructor.
  - intro bits. apply call_step.
    + exact (embedded_call f text bias value (putBuffer ip input (blank base size sp (dmem d)))
        FileOK Code Low High).
    + rewrite Slot. apply load_owned. intros i I. rewrite address_offset. apply Caller. lia.
  - rewrite Store. apply (frame_text sp (returnPC bias) (dmem before) bias text Low ltac:(lia) Top Size).
    exact (installed_text f text bias value (putBuffer ip input (blank base size sp (dmem d)))
      FileOK Size Low High).
  - intros x At. unfold AbiAddress in At. rewrite address_value by lia. lia.
  - constructor.
    + constructor; rewrite call_register by discriminate.
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * change (W 1441908 = W (Z.of_nat (List.length pins))). now rewrite Length.
    + rewrite call_register by discriminate. reflexivity.
    + rewrite X64CallHoare.call_stack. exact Slot.
    + intros i b Read.
      assert (Bound : (i < List.length input)%nat).
      { apply nth_error_Some. rewrite Read. discriminate. }
      rewrite Store, below_return by lia. rewrite External by lia.
      apply buffer_byte; [lia|exact Read].
    + intros i b Read.
      assert (Bound : (i < List.length pins)%nat).
      { apply nth_error_Some. rewrite Read. discriminate. }
      rewrite Store, below_return by lia. rewrite <- address_offset.
      unfold address. rewrite Pin.
      exact (embedded_pins f text pins bias value (putBuffer ip input (blank base size sp (dmem d)))
        FileOK DataPins Length Low High i b Read).
    + intros x At. rewrite Store, below_return by lia. rewrite External by lia.
      rewrite buffer_outside by lia. apply blank_byte; lia.
    + lia.
    + lia.
    + lia.
    + intros x At. lia.
    + intros x At. lia.
    + intros x At. lia.
    + rewrite Store. apply load_store_word.
    + intros x At. split; [|lia]. rewrite Store. apply store_ownership. exact (Caller x At).
    + lia.
    + exact Top.
Qed.

End AguaLELFMainCall.
Print Assumptions AguaLELFMainCall.prepare.
