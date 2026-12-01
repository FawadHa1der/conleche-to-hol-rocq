(** Both concrete front-selection stores retain every frontend arena and
    every array size; only the selected workspace cells can change. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLBceState
 AguaLFrontLowArrayFrame AguaLPrepFront.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLBceState AguaLFrontLowArrayFrame AguaLPrepFront.
Unset Implicit Arguments.
Module AguaLPrepFrontWriteFrame.
Theorem preparation_store_low m index value:LowArrayFrame m(set64 m(tier0 200)index value).
Proof.
 intros a Low;apply words_set64_other;intro Same;apply(f_equal arr)in Same;cbn[arr tier0]in Same;lia.
Qed.
Theorem prep_front_write_low m out used index found:LowArrayFrame m(prepFrontWrite m out used index found).
Proof.
 unfold prepFrontWrite;destruct(X64Words.eqb found(W 0));[apply preparation_store_low|].
 intros a Low;rewrite(preparation_store_low _ _ _ a Low);apply preparation_store_low;exact Low.
Qed.
Theorem prep_front_write_sizes m out used index found a:
 List.length(words(prepFrontWrite m out used index found)a)=List.length(words m a).
Proof. unfold prepFrontWrite;destruct(X64Words.eqb found(W 0));rewrite !size_set64;reflexivity. Qed.
Theorem prep_front_write_bytes m out used index found a:
 bytes(prepFrontWrite m out used index found)a=bytes m a.
Proof. unfold prepFrontWrite;destruct(X64Words.eqb found(W 0));reflexivity. Qed.
Theorem prep_front_write_outside m out used index found address:
 add out index<>address->sub(add used found)(W 1)<>address->
 readWord(prepFrontWrite m out used index found)(tier0 200)address=readWord m(tier0 200)address.
Proof.
 intros Out Used;unfold prepFrontWrite;destruct(X64Words.eqb found(W 0));rewrite read_word_set64_index by exact Out;[reflexivity|].
 apply read_word_set64_index;exact Used.
Qed.
End AguaLPrepFrontWriteFrame.
Print Assumptions AguaLPrepFrontWriteFrame.prep_front_write_low.
Print Assumptions AguaLPrepFrontWriteFrame.prep_front_write_outside.
