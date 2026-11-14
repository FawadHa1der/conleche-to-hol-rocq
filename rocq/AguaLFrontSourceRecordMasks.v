(** Actual word masks for typed source keys. Duplicate detection and seen-bit
    accumulation agree with the source natural-mask operations exactly. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontKeyOracle AguaLFrontRecordMasks
 AguaLFrontSubBitCode AguaLFrontSubBitValue AguaLFrontSubBitBounds ScanTypes.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontKeyOracle AguaLFrontRecordMasks
 AguaLFrontSubBitCode AguaLFrontSubBitValue AguaLFrontSubBitBounds ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordMasks.
Lemma key_word_code key:Z.to_nat(U(W(Z.of_nat(keyCode key))))=keyCode key.
Proof. destruct key;reflexivity. Qed.
Definition recordBit kind key:=subBitNatural(keyCode kind)(keyCode key).
Lemma record_bit_bound kind key:(recordBit kind key<32)%nat.
Proof. apply sub_bit_natural_bound. Qed.
Theorem record_bit_word m kind key:
 subBitValue m(W(Z.of_nat(keyCode kind)))(W(Z.of_nat(keyCode key)))=W(Z.of_nat(recordBit kind key)).
Proof. rewrite sub_bit_value,!key_word_code;reflexivity. Qed.
Theorem record_duplicate m seen kind key:(seen<32)%nat ->
 eqb(evalBin BAnd(W(Z.of_nat seen))(subBitValue m(W(Z.of_nat(keyCode kind)))(W(Z.of_nat(keyCode key)))))(W 0)=
 Nat.eqb(Nat.land seen(recordBit kind key))0.
Proof.
 intro Seen;rewrite record_bit_word,mask_and_word by(first[exact Seen|apply record_bit_bound]).
 change(W 0)with(W(Z.of_nat 0));apply mask_word_eq;[apply mask_land;exact Seen|lia].
Qed.
Theorem record_seen m seen kind key:(seen<32)%nat ->
 evalBin BOr(W(Z.of_nat seen))(subBitValue m(W(Z.of_nat(keyCode kind)))(W(Z.of_nat(keyCode key))))=
 W(Z.of_nat(Nat.lor seen(recordBit kind key))).
Proof.
 intro Seen;rewrite record_bit_word;apply mask_or_word;[exact Seen|apply record_bit_bound].
Qed.
Theorem record_seen_bound seen kind key:(seen<32)%nat ->(Nat.lor seen(recordBit kind key)<32)%nat.
Proof. intro Seen;apply mask_lor;[exact Seen|apply record_bit_bound]. Qed.
End AguaLFrontSourceRecordMasks.
Print Assumptions AguaLFrontSourceRecordMasks.record_duplicate.
Print Assumptions AguaLFrontSourceRecordMasks.record_seen.
