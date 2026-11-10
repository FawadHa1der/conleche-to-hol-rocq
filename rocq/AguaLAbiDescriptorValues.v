(** The ABI's literal setup values denote the physical layout fields.  Only
    the actual incoming pointer/length registers are assumed here. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaLTable AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiStores.
Import X64Words X64 AguaLTable AguaLPhysicalLayout AguaLAbiLayout AguaLAbiGeometry AguaLAbiStores.
Unset Implicit Arguments.
Module AguaLAbiDescriptorValues.
Local Opaque abiSlot abiStack abiWords Nat.pow.
Record SetupRegisters (registers:reg->word) base input inputLength pins pinLength : Prop := {
  setup_register_base : registers R8=address base;
  setup_register_input : registers RDI=address input;
  setup_register_input_length : registers RSI=address inputLength;
  setup_register_pins : registers RDX=address pins;
  setup_register_pin_length : registers RCX=address pinLength
}.
Lemma setup_relative registers base off : registers R8=address base ->
  setupValueOf registers (SetupAddr off)=address (base+off).
Proof. intro Base; cbn [setupValueOf]; rewrite Base; unfold address; rewrite U_W,W_add_mod,Nat2Z.inj_add; reflexivity. Qed.
Theorem setup_base_value t registers base input inputLength pins pinLength p : nb t=2 ->
  SetupRegisters registers base input inputLength pins pinLength ->
  setupValueOf registers (abiBase t p)=address (arrayAddress (abiLayout t base input inputLength pins pinLength) p).
Proof.
  intros NB [Base Input InputLength Pins PinLength]; unfold abiBase,nbuf; rewrite NB.
  destruct p as [|[|p]].
  - exact Input.
  - exact Pins.
  - change (setupValueOf registers (SetupAddr (abiOff t (Datatypes.S (Datatypes.S p))))=
      address (arrayAddress (abiLayout t base input inputLength pins pinLength) (Datatypes.S (Datatypes.S p)))).
    rewrite abi_layout_word_address by lia; apply setup_relative,Base.
Qed.
Theorem setup_length_value t registers base input inputLength pins pinLength p : nb t=2 ->
  SetupRegisters registers base input inputLength pins pinLength ->
  setupValueOf registers (abiLen t p)=address (arraySize (abiLayout t base input inputLength pins pinLength) p).
Proof.
  intros NB [Base Input InputLength Pins PinLength]; unfold abiLen,nbuf; rewrite NB.
  destruct p as [|[|p]].
  - exact InputLength.
  - exact PinLength.
  - change (address (abiSz t (wAt t (Datatypes.S (Datatypes.S p))))=
      address (arraySize (abiLayout t base input inputLength pins pinLength) (Datatypes.S (Datatypes.S p)))).
    rewrite abi_layout_word_size by lia; reflexivity.
Qed.
Theorem setup_halves_value t registers base input inputLength pins pinLength p : nb t=2 -> (2<=p)%nat ->
  setupValueOf registers (abiLen32 t p)=address (2*arraySize (abiLayout t base input inputLength pins pinLength) p).
Proof.
  intros NB Word; unfold abiLen32; rewrite NB,(proj2 (Nat.ltb_ge p 2) Word).
  cbn [setupValueOf]; rewrite abi_layout_word_size by exact Word; reflexivity.
Qed.
Print Assumptions setup_base_value.
End AguaLAbiDescriptorValues.
