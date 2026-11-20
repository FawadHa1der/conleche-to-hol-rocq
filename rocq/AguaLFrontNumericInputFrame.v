(** The source decimal boundary and packed/scalar value depend only on
    input bytes. Arena and pool allocation cannot change numeric payloads. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontEscapeRun AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontReadNatPacked AguaLFrontReadNatScalar AguaLFrontReadNatExecution AguaLFrontReadNatValue.
Import ListNotations X64Words AguaL AguaLFrontEscapeRun AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontReadNatPacked AguaLFrontReadNatScalar AguaLFrontReadNatExecution AguaLFrontReadNatValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNumericInputFrame.
Theorem num_end_input_frame m after i:bytes after 243=bytes m 243->numEndValue after i=numEndValue m i.
Proof. intro Bytes;unfold numEndValue,skipValue,escapeScan,len8;rewrite Bytes;reflexivity. Qed.
Theorem read_scalar_input_frame fuel m after i ending acc:
 bytes after 243=bytes m 243->readScalar fuel after i ending acc=readScalar fuel m i ending acc.
Proof.
 intro Bytes;revert i acc;induction fuel as[|fuel IH];intros i acc;[reflexivity|].
 cbn[readScalar];destruct(U ending<=?U i);[reflexivity|].
 unfold decimalStep;rewrite Bytes;apply IH.
Qed.
Theorem read_nat_model_input_frame fuel m after i ending:
 bytes after 243=bytes m 243->readNatModel fuel after i ending=readNatModel fuel m i ending.
Proof.
 intro Bytes;unfold readNatModel,len8,readOneValue,readTwoValue;rewrite Bytes,(read_scalar_input_frame fuel m after i ending(W 0)Bytes);reflexivity.
Qed.
Theorem read_nat_value_input_frame m after i ending:
 bytes after 243=bytes m 243->readNatValue after i ending=readNatValue m i ending.
Proof. intro Bytes;unfold readNatValue;rewrite(read_nat_model_input_frame _ m after i ending Bytes);reflexivity. Qed.
End AguaLFrontNumericInputFrame.
Print Assumptions AguaLFrontNumericInputFrame.read_nat_value_input_frame.
