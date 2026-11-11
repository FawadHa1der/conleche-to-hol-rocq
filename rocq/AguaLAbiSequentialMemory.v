(** Exact source heap reshaping at ca_check_seq: empty byte/output/seed
    arrays, the header prefix of the old output, and unchanged other words.
    No declared-heap restriction is introduced. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceFacts AguaLHeapWrites
  AguaLAbiSequential AguaLAbiSequentialFacts.
Import ListNotations X64Words AguaLBceFacts AguaLHeapWrites AguaLAbiSequential AguaLAbiSequentialFacts.
Unset Implicit Arguments.
Module AguaLAbiSequentialMemory.
Lemma firstn_lookup {A} (xs:list A) n i value : nth_error (firstn n xs) i=Some value ->
  nth_error xs i=Some value /\ (i<n)%nat.
Proof.
  revert xs i; induction n as [|n IH]; intros xs i At.
  - destruct i; discriminate.
  - destruct xs as [|head xs]; [destruct i; discriminate|].
    destruct i as [|i]; cbn in At |- *.
    + split; [exact At|lia].
    + destruct (IH xs i At) as [Found Bound]; split; [exact Found|lia].
Qed.
Lemma seq_memory_bytes m out hdrf ctlf hw a : AguaL.bytes (seqMem0 m out hdrf ctlf hw) a=[].
Proof. reflexivity. Qed.
Lemma seq_memory_globals m out hdrf ctlf hw : AguaL.globals (seqMem0 m out hdrf ctlf hw)=AguaL.globals m.
Proof. reflexivity. Qed.
Lemma seq_empty_words m out hdrf ctlf hw a : seqEmpty out ctlf a=true ->
  AguaL.words (seqMem0 m out hdrf ctlf hw) a=[].
Proof. intro Empty; cbn [seqMem0 AguaL.words]; rewrite Empty; reflexivity. Qed.
Lemma seq_header_words m out hdrf ctlf hw : hdrf<>out -> hdrf<>ctlf ->
  AguaL.words (seqMem0 m out hdrf ctlf hw) (AguaL.tier0 hdrf)=firstn hw (AguaL.words m (AguaL.tier0 out)).
Proof.
  intros Out Ctl; assert (Empty:seqEmpty out ctlf (AguaL.tier0 hdrf)=false).
  { apply seq_empty_false; split; intro Equal; inversion Equal; contradiction. }
  cbn [seqMem0 AguaL.words]; rewrite Empty,tierEq_self; reflexivity.
Qed.
Lemma seq_other_words m out hdrf ctlf hw a : a<>AguaL.tier0 out -> a<>AguaL.tier0 hdrf -> a<>AguaL.tier0 ctlf ->
  AguaL.words (seqMem0 m out hdrf ctlf hw) a=AguaL.words m a.
Proof.
  intros Out Hdr Ctl; assert (Empty:seqEmpty out ctlf a=false) by (apply seq_empty_false; auto).
  assert (Header:AguaL.tierEq a (AguaL.tier0 hdrf)=false).
  { apply not_true_iff_false; intro Equal; apply Hdr,tierEq_eq,Equal. }
  cbn [seqMem0 AguaL.words]; rewrite Empty,Header; reflexivity.
Qed.
Theorem seq_header_lookup m out hdrf ctlf hw i value : hdrf<>out -> hdrf<>ctlf ->
  nth_error (AguaL.words (seqMem0 m out hdrf ctlf hw) (AguaL.tier0 hdrf)) i=Some value ->
  nth_error (AguaL.words m (AguaL.tier0 out)) i=Some value /\ (i<hw)%nat.
Proof. intros Out Ctl; rewrite seq_header_words by assumption; apply firstn_lookup. Qed.
Print Assumptions seq_header_lookup.
End AguaLAbiSequentialMemory.
