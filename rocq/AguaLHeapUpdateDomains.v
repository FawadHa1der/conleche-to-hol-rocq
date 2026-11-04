(** Exact source heap write domains, including repeated forward copies.
    These are projection equalities on source data, not assumptions about
    generated execution or successful compilation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import AguaL AguaLBceFacts.
Import AguaLBceFacts.
Set Implicit Arguments.
Module AguaLHeapUpdateDomains.
Record ByteHeapUpdate m m' a : Prop := {
  byte_update_other : forall b,b<>a -> AguaL.bytes m' b=AguaL.bytes m b;
  byte_update_words : forall b,AguaL.words m' b=AguaL.words m b;
  byte_update_globals : forall g,AguaL.globals m' g=AguaL.globals m g
}.
Record WordHeapUpdate m m' a : Prop := {
  word_update_bytes : forall b,AguaL.bytes m' b=AguaL.bytes m b;
  word_update_other : forall b,b<>a -> AguaL.words m' b=AguaL.words m b;
  word_update_globals : forall g,AguaL.globals m' g=AguaL.globals m g
}.
Lemma byte_heap_update_refl m a : ByteHeapUpdate m m a.
Proof. constructor; reflexivity. Qed.
Lemma word_heap_update_refl m a : WordHeapUpdate m m a.
Proof. constructor; reflexivity. Qed.
Lemma word_heap_update_trans m m' m'' a : WordHeapUpdate m m' a -> WordHeapUpdate m' m'' a -> WordHeapUpdate m m'' a.
Proof.
  intros P Q; constructor.
  - intro b; rewrite (word_update_bytes Q),(word_update_bytes P); reflexivity.
  - intros b Other; rewrite (word_update_other Q Other),(word_update_other P Other); reflexivity.
  - intro g; rewrite (word_update_globals Q),(word_update_globals P); reflexivity.
Qed.
Theorem set8_heap_update m a i v : ByteHeapUpdate m (AguaL.set8 m a i v) a.
Proof.
  constructor; cbn [AguaL.set8 AguaL.bytes AguaL.words AguaL.globals]; try reflexivity.
  intros b Other; destruct (Nat.eqb b a) eqn:Eq; [apply Nat.eqb_eq in Eq; contradiction|reflexivity].
Qed.
Theorem set64_heap_update m a i v : WordHeapUpdate m (AguaL.set64 m a i v) a.
Proof.
  constructor; cbn [AguaL.set64 AguaL.bytes AguaL.words AguaL.globals]; try reflexivity.
  intros b Other; destruct (AguaL.tierEq b a) eqn:Eq; [apply tierEq_eq in Eq; contradiction|reflexivity].
Qed.
Theorem set32_heap_update m a i v : WordHeapUpdate m (AguaL.set32 m a i v) a.
Proof. apply set64_heap_update. Qed.
Theorem copy64_heap_update n m a i source start : WordHeapUpdate m (AguaL.copy64 m a i source start n) a.
Proof.
  revert m i start; induction n; intros m i start; cbn [AguaL.copy64]; [apply word_heap_update_refl|].
  eapply word_heap_update_trans; [apply set64_heap_update|apply IHn].
Qed.
Theorem copy8w_heap_update n m a i bytes start : WordHeapUpdate m (AguaL.copy8w m a i bytes start n) a.
Proof.
  revert m i start; induction n; intros m i start; cbn [AguaL.copy8w]; [apply word_heap_update_refl|].
  eapply word_heap_update_trans; [apply set64_heap_update|apply IHn].
Qed.
Print Assumptions copy64_heap_update.
Print Assumptions copy8w_heap_update.
End AguaLHeapUpdateDomains.
