(** Level handles stay readable as the graph grows. A particular stack
    index retains its value only while live. Range tracks the level
    slice ending at CTL[137], including the no-wrap arithmetic. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontIdGet
  AguaLPendingStackSafe AguaLPendingStackPush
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
Module Stk := AguaLPendingStackSafe.
Module Psh := AguaLPendingStackPush.
Definition Post m t := C.Post m t /\ forall x, Readable m x -> Readable t x.
Definition Cells m base n := forall i, U i < U n -> Cell m (add base i).
Definition Range m base n :=
  U base + U n = U (Stk.top m) /\ Cells m base n.
Definition Entry owner s :=
  (owner = "infer_pis" -> Range (heap s) (locals s 7) (locals s 5)) /\
  (owner = "infer_pis_leaf" -> Range (heap s) (locals s 6) (locals s 4)).
Lemma identity m : C.Good m -> Post m m.
Proof. intro Before. split;[exact (C.identity m Before)|intros j Read;exact Read]. Qed.
Lemma chain m t w : Post m t -> Post t w -> Post m w.
Proof.
  intros [A B] [D E]. split;[exact (C.chain _ _ _ A D)|]. intros j H. exact (E j (B j H)).
Qed.

Local Opaque U W add.
Lemma position m base n : Range m base n -> add base n = Stk.top m.
Proof.
  intros [At _]. apply U_injective. rewrite add_unsigned,At,Z.mod_small;
    [reflexivity|exact (U_range _)].
Qed.
Lemma keep m t base n :
  Post m t -> Stk.Frame m t -> Range m base n -> Range t base n.
Proof.
  intros [_ Grow] [Top Same] [At Read]. split;[now rewrite Top|].
  intros i Small. assert (Bound : U (add base i) < U (Stk.top m)).
  { pose proof (U_range base). pose proof (U_range i). pose proof (U_range (Stk.top m)).
    rewrite add_unsigned,Z.mod_small;lia. }
  unfold Cell. rewrite (Same _ Bound). exact (Grow _ (Read _ Small)).
Qed.
Lemma domain s : Range (heap s) (locals s 6) (locals s 4) -> F.Domain s.
Proof.
  intros [_ Prefix] i x Small Read. rewrite <- (front_id_ld64 _ _ _ _ Read). exact (Prefix i Small).
Qed.
Lemma one m base : Cell m base -> Cells m base (W 1).
Proof.
  intros Read i Small. rewrite F.one in Small.
  assert (Eq : i = W 0) by (apply U_injective;rewrite F.zero;pose proof (U_range i);lia).
  rewrite Eq,add_zero. exact Read.
Qed.
Lemma next m base n :
  Range m base n -> Cell m (add base n) -> U (add base n) + 1 < wordModulus ->
  Cells m base (add n (W 1)).
Proof.
  intros Before Last Large i Small.
  rewrite (position _ _ _ Before) in Large. destruct Before as [At Read].
  pose proof (U_range base). rewrite (Psh.succ n ltac:(lia)) in Small.
  destruct (Z.eq_dec (U i) (U n)) as [Same|Earlier].
  - apply U_injective in Same. subst i. exact Last.
  - apply Read. lia.
Qed.
Lemma publish m t base n :
  Post m t -> words t (tier0 145) = words m (tier0 145) ->
  Stk.top t = add base n -> U base + U n < wordModulus -> Cells m base n ->
  Range t base n.
Proof.
  intros [_ Grow] Same Top Bound Read. split.
  - rewrite Top,add_unsigned,Z.mod_small;[reflexivity|pose proof (U_range base);pose proof (U_range n);lia].
  - intros i Small. unfold Cell,readWord. rewrite Same. exact (Grow _ (Read _ Small)).
Qed.
Lemma extend m t base n :
  Post m t -> words t (tier0 145) = words m (tier0 145) ->
  Stk.top t = add base (add n (W 1)) ->
  Range m base n -> Cell m (add base n) -> U (add base n) + 1 < wordModulus ->
  Range t base (add n (W 1)).
Proof.
  intros After Same Top Before Last Large.
  refine (publish _ _ _ _ After Same Top _ (next _ _ _ Before Last Large)).
  rewrite (position _ _ _ Before) in Large. destruct Before as [At _].
  pose proof (U_range base). rewrite (Psh.succ n ltac:(lia)). lia.
Qed.
Lemma unchanged m t :
  C.Good m -> C.Post m t -> words t (tier0 145) = words m (tier0 145) -> Post m t.
Proof.
  intros Before After _. split;[exact After|]. intro x. exact (C.preserve _ _ _ Before After).
Qed.
Lemma store m a j v :
  C.Good m -> C.Post m (set64 m (tier0 a) j v) -> Post m (set64 m (tier0 a) j v).
Proof.
  intros Before After. split;[exact After|]. intro x. exact (C.preserve _ _ _ Before After).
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
