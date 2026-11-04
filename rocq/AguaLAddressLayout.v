(** The actual copy-loop endpoint comparison requires arrays and ROM to
    have nonwrapping extents. These explicit physical-layout inequalities
    are preserved by source size preservation and stable table registers. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaL AguaLBceFacts AguaLHeapView AguaLTable AguaLWordArrays AguaLStableBases.
Import ListNotations X64Words X64 AguaLBceFacts AguaLHeapView AguaLTable AguaLWordArrays AguaLStableBases.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLAddressLayout.
Record AddressLayout t w l d : Prop := {
  address_bytes : forall a,dom8 t a=true -> U (byteBase w a)+Z.of_nat (List.length (AguaL.bytes (AguaL.heap l) a))<wordModulus;
  address_words : forall a,dom64 t a=true -> U (wordBase w a)+8*Z.of_nat (List.length (AguaL.words (AguaL.heap l) a))<wordModulus;
  address_rom : U (descriptor d (AguaLTable.romBase t))+Z.of_nat (List.length (AguaLTable.rom t))<wordModulus
}.
Theorem address_layout_preserved t w l l' d u : AddressLayout t w l d -> SameSizes l l' -> StableBases d u -> AddressLayout t w l' u.
Proof.
  intros Layout Sizes Bases; constructor.
  - intros a Dom; rewrite (proj1 Sizes a); exact (address_bytes Layout a Dom).
  - intros a Dom; rewrite (proj2 Sizes a); exact (address_words Layout a Dom).
  - rewrite (stable_descriptor _ Bases); exact (address_rom Layout).
Qed.
Lemma word_copy_endpoint t w l d a index count : AddressLayout t w l d -> dom64 t a=true ->
  U index+U count<=Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)) ->
  U (wordPointer (wordBase w a) index)+8*U count<wordModulus.
Proof.
  intros Layout Dom Bound; pose proof (address_words Layout a Dom); pose proof (U_range index); pose proof (U_range count); pose proof (U_range (wordBase w a)).
  unfold wordPointer; rewrite U_W,Z.mod_small by lia; lia.
Qed.
Lemma byte_copy_endpoint base xs index count : U base+Z.of_nat (List.length xs)<wordModulus ->
  U index+U count<=Z.of_nat (@List.length byte xs) -> U (W (U base+U index))+U count<wordModulus.
Proof.
  intros Layout Bound; pose proof (U_range index); pose proof (U_range count); pose proof (U_range base).
  rewrite U_W,Z.mod_small by lia; lia.
Qed.
Print Assumptions address_layout_preserved.
Print Assumptions word_copy_endpoint.
End AguaLAddressLayout.
