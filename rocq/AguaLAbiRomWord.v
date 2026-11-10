(** Concrete little-endian ROM encoding, proved from finite byte/word
    representations rather than an assumed host serialization operation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64Memory AguaLAbiStores.
Import ListNotations X64Words X64Memory AguaLAbiStores.
Set Implicit Arguments.
Module AguaLAbiRomWord.
Lemma little_endian_range bs : (0<=littleEndian bs<bytesModulus (List.length bs))%Z.
Proof.
  induction bs as [|b bs IH]; [change (0<=0<1)%Z; lia|].
  change (0<=UB b+256*littleEndian bs<256*bytesModulus (List.length bs))%Z.
  pose proof (UB_range b); lia.
Qed.
Lemma little_endian_step b bs :
  (littleEndian (b::bs)/256=littleEndian bs)%Z /\ B (littleEndian (b::bs))=b.
Proof.
  pose proof (Z.div_mod (littleEndian (b::bs)) 256 ltac:(lia)) as Div.
  pose proof (Z.mod_pos_bound (littleEndian (b::bs)) 256 ltac:(lia)) as Mod.
  pose proof (UB_range b) as Byte; cbn [littleEndian] in *.
  assert (Quotient:((UB b+256*littleEndian bs)/256=littleEndian bs)%Z) by lia.
  split; [exact Quotient|apply (@unsigned_injective 8)].
  change (UB (B (UB b+256*littleEndian bs))=UB b); rewrite UB_B; lia.
Qed.
Theorem little_endian_byte bs i b : nth_error bs i=Some b -> byteAt i (littleEndian bs)=b.
Proof.
  revert i b; induction bs as [|head bs IH]; intros i b At; [destruct i; discriminate|].
  destruct i as [|i]; cbn [nth_error] in At.
  - inversion At; subst b; cbn [byteAt]; apply little_endian_step.
  - cbn [byteAt]; rewrite (proj1 (little_endian_step head bs)); apply IH,At.
Qed.
Theorem rom_word_unsigned bs : (List.length bs<=8)%nat ->
  U (romWord bs)=littleEndian (bs++repeat (B 0) (8-List.length bs)).
Proof.
  intro Size; unfold romWord; rewrite U_W; apply Z.mod_small.
  pose proof (little_endian_range (bs++repeat (B 0) (8-List.length bs))) as Range.
  rewrite length_app,repeat_length in Range.
  replace (List.length bs+(8-List.length bs))%nat with 8%nat in Range by lia; exact Range.
Qed.
Theorem rom_word_byte bs i b : (List.length bs<=8)%nat -> nth_error bs i=Some b -> byteAt i (U (romWord bs))=b.
Proof.
  intros Size At; rewrite rom_word_unsigned by exact Size; apply little_endian_byte.
  rewrite nth_error_app1; [exact At|apply nth_error_Some; rewrite At; discriminate].
Qed.
Print Assumptions rom_word_byte.
End AguaLAbiRomWord.
