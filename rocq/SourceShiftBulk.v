(** The actual dependency-aware bulk substitution commutes with fvar
    renaming, including recursive substitution inside earlier replacements. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax ListInstantiation SourceShift.
Import ListNotations.
Unset Implicit Arguments.
Module SourceShiftBulk.
Import ListInstantiation SourceShift.
Lemma walk:forall e p count f g d,(forall k d,g k d=shift p(f k d)) ->
  ListInstantiation.walk g count(shift p e)d=shift p(ListInstantiation.walk f count e d).
Proof.
  induction e;intros p count f g d h;cbn[shift ListInstantiation.walk];try reflexivity.
  - destruct(n<?d);[reflexivity|destruct(n-d<?count);[apply h|reflexivity]].
  - destruct(p<=?n);reflexivity.
  - rewrite (IHe1 p count f g d h),(IHe2 p count f g d h);reflexivity.
  - rewrite (IHe1 p count f g d h),(IHe2 p count f g(S d)h);reflexivity.
  - rewrite (IHe1 p count f g d h),(IHe2 p count f g(S d)h);reflexivity.
  - rewrite (IHe1 p count f g d h),(IHe2 p count f g d h),(IHe3 p count f g(S d)h);reflexivity.
  - rewrite (IHe p count f g d h);reflexivity.
Qed.
Theorem bounded:forall fuel p vs e d,
  ListInstantiation.bounded fuel(map(shift p)vs)(shift p e)d=shift p(ListInstantiation.bounded fuel vs e d).
Proof.
  induction fuel;intros p vs e d;[reflexivity|];cbn[ListInstantiation.bounded];rewrite length_map.
  apply walk;intros k d';rewrite firstn_map.
  change(ListInstantiation.bounded fuel(map(shift p)(firstn k vs))
    (nth k(map(shift p)vs)(shift p(EBVar 0)))d'=
    shift p(ListInstantiation.bounded fuel(firstn k vs)(nth k vs(EBVar 0))d')).
  rewrite(map_nth(shift p)vs(EBVar 0)k);apply IHfuel.
Qed.
Theorem instantiate:forall p e vs d,
  instantiateList(shift p e)(map(shift p)vs)d=shift p(instantiateList e vs d).
Proof. intros;unfold instantiateList;rewrite length_map;apply bounded. Qed.
End SourceShiftBulk.
Print Assumptions SourceShiftBulk.instantiate.
