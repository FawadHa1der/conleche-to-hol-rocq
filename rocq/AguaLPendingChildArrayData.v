(** Stack cells may be reused by nested inference. A cell already
    containing a readable level continues to contain a readable level.
    No assumption on the other cells or on the initial array is used. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontIdGet
  AguaLPendingWorkerGraphEffects AguaLPendingChildRead AguaLPendingChildFold.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontIdGet
  AguaLPendingWorkerGraphEffects.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingChildArrayData.
Module C := AguaLPendingChildRead.
Module F := AguaLPendingChildFold.
Definition Cell m j := Readable m (readWord m (tier0 145) j).
Definition Slots m t := forall j, Cell m j -> Cell t j.
Definition Post m t := C.Post m t /\ Slots m t.
Definition Range m base n := forall i, U i < U n -> Cell m (add base i).
Definition Entry owner s :=
  (owner = "infer_pis" -> Range (heap s) (locals s 7) (locals s 5)) /\
  (owner = "infer_pis_leaf" -> Range (heap s) (locals s 6) (locals s 4)).
Lemma identity m : C.Good m -> Post m m.
Proof. intro Before. split;[exact (C.identity m Before)|intros j Read;exact Read]. Qed.
Lemma chain m t w : Post m t -> Post t w -> Post m w.
Proof.
  intros [A B] [D E]. split;[exact (C.chain _ _ _ A D)|]. intros j H. exact (E j (B j H)).
Qed.
Lemma keep m t base n : Post m t -> Range m base n -> Range t base n.
Proof. intros [_ Slots] Before i Small. exact (Slots _ (Before i Small)). Qed.
Lemma domain s : Range (heap s) (locals s 6) (locals s 4) -> F.Domain s.
Proof.
  intros Prefix i x Small Read. rewrite <- (front_id_ld64 _ _ _ _ Read). exact (Prefix i Small).
Qed.
Lemma one m base : Cell m base -> Range m base (W 1).
Proof.
  intros Read i Small. rewrite F.one in Small.
  assert (Eq : i = W 0) by (apply U_injective; rewrite F.zero;pose proof (U_range i);lia).
  rewrite Eq,add_zero. exact Read.
Qed.
Local Opaque U W add.
Lemma next m base n :
  Range m base n -> Cell m (add base n) -> Range m base (add n (W 1)).
Proof.
  intros Previous Last i Small. rewrite add_unsigned,F.one in Small.
  pose proof (U_range n) as Bounds.
  assert (Le : U i <= U n).
  { destruct (Z.eq_dec (U n + 1) wordModulus) as [Wrap|Exact].
    - rewrite Wrap,Z.mod_same in Small by lia. pose proof (U_range i). lia.
    - rewrite Z.mod_small in Small by lia. lia. }
  destruct (Z.eq_dec (U i) (U n)) as [Same|Earlier].
  - apply U_injective in Same. subst i. exact Last.
  - apply Previous. lia.
Qed.
Lemma unchanged m t :
  C.Good m -> C.Post m t -> words t (tier0 145) = words m (tier0 145) -> Post m t.
Proof.
  intros Before After Same. split; [exact After|]. intros j Read. unfold Cell,readWord.
  rewrite Same. exact (C.preserve _ _ _ Before After Read).
Qed.
Lemma store m a j v :
  C.Good m -> C.Post m (set64 m (tier0 a) j v) ->
  (a = 145%nat -> Readable m v) -> Post m (set64 m (tier0 a) j v).
Proof.
  intros Before After Value. split;[exact After|]. intros i Read. unfold Cell.
  rewrite read_word_set64. apply (C.preserve _ _ _ Before After).
  destruct (tierEq (tier0 145) (tier0 a) && X64Words.eqb j i &&
    bound j (words m (tier0 a))) eqn:Hit;[|exact Read].
  apply andb_true_iff in Hit as [Pair _]. apply andb_true_iff in Pair as [Array _].
  change (Nat.eqb 145 a && true = true) in Array.
  apply andb_true_iff in Array as [Same _]. apply Nat.eqb_eq in Same.
  exact (Value (eq_sym Same)).
Qed.
Lemma inserted m j v :
  C.Good m -> Post m (set64 m (tier0 145) j v) -> Readable m v ->
  bound j (words m (tier0 145)) = true -> Cell (set64 m (tier0 145) j v) j.
Proof.
  intros Before [After _] Value Inside. unfold Cell.
  rewrite read_word_set64,X64Words.eqb_refl,Inside.
  exact (C.preserve _ _ _ Before After Value).
Qed.
Lemma packed m a u j v : a <> 145%nat ->
  words (set32 m (tierA a u) j v) (tier0 145) = words m (tier0 145).
Proof.
  intro Other. unfold set32. cbn [set64 words].
  assert (Miss : tierEq (tier0 145) (tierA a u) = false).
  { change (Nat.eqb 145 a && Bool.eqb false (hi (tierA a u)) = false).
    assert (Different : Nat.eqb 145 a = false) by (apply Nat.eqb_neq;congruence).
    rewrite Different. reflexivity. }
  rewrite Miss. reflexivity.
Qed.
End AguaLPendingChildArrayData.
Print Assumptions AguaLPendingChildArrayData.next AguaLPendingChildArrayData.store.
