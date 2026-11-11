(** The pinned store library's full two-tier relation: ordered records,
    key/handle map, open-addressing slots and growable physical layout.
    Concrete constructor relations instantiate R/hash/keyPredicate. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaRelation.
Definition TierLayout s m t :=
  Z.of_nat (List.length (words m (tierA (slotArray s) t)))<2305843009213693952 /\
  8<=U (slotCount (slotArray s) m t) /\ U (slotCount (slotArray s) m t) mod 8=0 /\
  2+U (slotOffset (slotArray s) m t)+2*U (slotCount (slotArray s) m t)<=
    Z.of_nat (List.length (words m (tierA (slotArray s) t))) /\
  (t=W 0 -> slotOffset (slotArray s) m t=W 0).
Definition GrowRelation s m := TierLayout s m (W 0) /\ TierLayout s m (W 1).
Definition SlotsOK s (hash:mem->word->word->word) (keyPredicate:mem->word->word->word->Prop) m t c :=
  (forall j,U j<U (slotCount (slotArray s) m t) -> U (slotValue s m t j)<=Z.of_nat c) /\
  (forall j,U j<U (slotCount (slotArray s) m t) -> slotValue s m t j<>W 0 ->
    keyPredicate m t (sub (slotValue s m t j) (W 1)) (slotKey s m t j)) /\
  forall i,U i<Z.of_nat c -> exists d,
    slotValue s m t (walk (slotCount (slotArray s) m t)
      (home (hash m t i) (slotCount (slotArray s) m t)) d)=add i (W 1) /\
    forall e,(e<d)%nat -> slotValue s m t (walk (slotCount (slotArray s) m t)
      (home (hash m t i) (slotCount (slotArray s) m t)) e)<>W 0.
Definition TierRelation A D k s (eq:A->A->bool) (R:mem->word->word->A->Prop) hash keyPredicate m t
    (tb:table A (handle k) D) :=
  U (count s m t)=Z.of_nat (List.length (nodes tb)) /\
  Z.of_nat (List.length (nodes tb))<=nodeCapacity s /\
  U (recordWidth s)*Z.of_nat (List.length (nodes tb))<=
    Z.of_nat (List.length (words m (tierA (recordArray s) t))) /\
  (forall i a,nth_error (nodes tb) (Z.to_nat (U i))=Some a -> R m t i a) /\
  (forall i a,nth_error (nodes tb) (Z.to_nat (U i))=Some a ->
    find eq tb a=Some (decode (makeHandle s t i))) /\
  (forall a x,find eq tb a=Some x -> nth_error (nodes tb) (Z.to_nat (index x))=Some a) /\
  SlotsOK s hash keyPredicate m t (List.length (nodes tb)).
Definition StoreRelation A D k s eq R hash keyPredicate m on (persistent scratch:table A (handle k) D) :=
  (U (countAddress s)+2<=Z.of_nat (List.length (words m (tier0 1))) /\
    U (readWord m (tier0 1) (W 62))<4611686022722355200) /\
  negb (eqb (readWord m (tier0 1) (W 1)) (W 0))=on /\
  TierRelation A D k s eq R hash keyPredicate m (W 0) persistent /\
  TierRelation A D k s eq R hash keyPredicate m (W 1) scratch /\ GrowRelation s m.

Theorem tier_relation_empty A D k s eq R hash keyPredicate m t :
  count s m t=W 0 ->
  (forall j,U j<U (slotCount (slotArray s) m t) -> slotValue s m t j=W 0) ->
  TierRelation A D k s eq R hash keyPredicate m t (empty A (handle k) D).
Proof.
  intros Count Empty; unfold TierRelation; cbn [empty nodes find entries findEntry List.length].
  split; [rewrite Count; reflexivity|split].
  - unfold nodeCapacity; destruct (wideRecords s); lia.
  - split; [pose proof (U_range (recordWidth s)); lia|].
    split; [intros i a; rewrite nth_error_nil; discriminate|].
    split; [intros i a; rewrite nth_error_nil; discriminate|].
    split; [discriminate|].
    unfold SlotsOK; split.
    + intros j Inside; rewrite Empty by exact Inside; rewrite zero_unsigned; lia.
    + split; [intros j Inside Nonzero; rewrite Empty in Nonzero by exact Inside; contradiction|].
      intros i Impossible; pose proof (U_range i); lia.
Qed.
Theorem store_relation_empty A D k s eq R hash keyPredicate m :
  U (countAddress s)+2<=Z.of_nat (List.length (words m (tier0 1))) ->
  (forall x,readWord m (tier0 1) x=W 0) -> GrowRelation s m ->
  (forall t j,(t=W 0 \/ t=W 1) -> U j<U (slotCount (slotArray s) m t) -> slotValue s m t j=W 0) ->
  StoreRelation A D k s eq R hash keyPredicate m false (empty A (handle k) D) (empty A (handle k) D).
Proof.
  intros Ctl Zero Grow Slots; unfold StoreRelation.
  split; [split; [exact Ctl|rewrite Zero,zero_unsigned; lia]|].
  split; [rewrite Zero,X64Words.eqb_refl; reflexivity|].
  split; [apply tier_relation_empty; [unfold count; apply Zero|intros; apply Slots; auto]|].
  split; [apply tier_relation_empty; [unfold count; apply Zero|intros; apply Slots; auto]|exact Grow].
Qed.
Print Assumptions store_relation_empty.
End AguaLArenaRelation.
