(** Raw slot geometry for the doubled table. This separates the in-place
    growth invariant from mutable header words and proves all store bounds. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaGrowthFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaGrowthFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowthGeometry.
Definition RawLayout a ob n m := 2<=U ob /\ U ob+2*U n<=Z.of_nat (List.length (words m a)) /\
  Z.of_nat (List.length (words m a))<2305843009213693952.
Definition rawAddress ob j := add ob (mul j (W 2)).
Definition rawKeyAddress ob j := add (rawAddress ob j) (W 1).
Local Opaque U W add mul.
Theorem raw_addresses_value a ob n m j : RawLayout a ob n m -> U j<U n ->
  U (rawAddress ob j)=U ob+2*U j /\ U (rawKeyAddress ob j)=U ob+2*U j+1.
Proof.
  intros [Lo [Room Len]] Index; pose proof (U_range ob) as O; pose proof (U_range j) as J.
  assert (Two:U (W 2)=2) by reflexivity; assert (One:U (W 1)=1) by reflexivity.
  assert (Product:U (mul j (W 2))=2*U j).
  { rewrite mul_unsigned,Two,Z.mod_small; unfold wordModulus; lia. }
  assert (Value:U (rawAddress ob j)=U ob+2*U j).
  { unfold rawAddress; rewrite add_unsigned,Product,Z.mod_small; unfold wordModulus; lia. }
  split; [exact Value|]; unfold rawKeyAddress; rewrite add_unsigned,Value,One,Z.mod_small; unfold wordModulus; lia.
Qed.
Theorem raw_addresses_inside a ob n m j : RawLayout a ob n m -> U j<U n ->
  bound (rawAddress ob j) (words m a)=true /\ bound (rawKeyAddress ob j) (words m a)=true.
Proof.
  intros Layout Index; destruct (raw_addresses_value a ob n m j Layout Index) as [V K].
  destruct Layout as [Lo [Room Len]]; unfold bound; rewrite V,K; split; apply Z.ltb_lt; lia.
Qed.
Theorem raw_address_injective a ob n m j k : RawLayout a ob n m -> U j<U n -> U k<U n ->
  (rawAddress ob j=rawAddress ob k <-> j=k) /\ (rawKeyAddress ob j=rawKeyAddress ob k <-> j=k).
Proof.
  intros Layout J K; destruct (raw_addresses_value a ob n m j Layout J) as [JV JK];
    destruct (raw_addresses_value a ob n m k Layout K) as [KV KK].
  split; split; intro Eq; try (subst k; reflexivity); apply (f_equal U) in Eq; apply U_injective;
    rewrite ?JV,?JK,?KV,?KK in Eq; lia.
Qed.
Theorem raw_key_not_value a ob n m j k : RawLayout a ob n m -> U j<U n -> U k<U n ->
  rawKeyAddress ob j<>rawAddress ob k.
Proof.
  intros Layout J K Same; apply (f_equal U) in Same;
    destruct (raw_addresses_value a ob n m j Layout J) as [JV JK];
    destruct (raw_addresses_value a ob n m k Layout K) as [KV KK]; rewrite JK,KV in Same; lia.
Qed.
Theorem raw_address_eqb a ob n m j k : RawLayout a ob n m -> U j<U n -> U k<U n ->
  eqb (rawAddress ob j) (rawAddress ob k)=eqb j k /\ eqb (rawKeyAddress ob j) (rawKeyAddress ob k)=eqb j k.
Proof.
  intros Layout J K; destruct (raw_address_injective a ob n m j k Layout J K) as [V Key].
  split; apply eq_true_iff_eq; rewrite !eqb_spec; assumption.
Qed.
Theorem raw_addresses_header a ob n m j q : RawLayout a ob n m -> U j<U n -> U q<2 ->
  rawAddress ob j<>q /\ rawKeyAddress ob j<>q.
Proof.
  intros Layout Index Header; destruct (raw_addresses_value a ob n m j Layout Index) as [V K].
  destruct Layout as [Lo [Room Len]]; pose proof (U_range j); split; intro Same; apply (f_equal U) in Same;
    rewrite ?V,?K in Same; lia.
Qed.
Theorem raw_layout_frame a ob n m mf : GrowthFrame a m mf -> RawLayout a ob n m -> RawLayout a ob n mf.
Proof. intros Frame Layout; unfold RawLayout; rewrite (growth_sizes a m mf Frame a); exact Layout. Qed.
Print Assumptions raw_addresses_inside.
End AguaLArenaGrowthGeometry.
