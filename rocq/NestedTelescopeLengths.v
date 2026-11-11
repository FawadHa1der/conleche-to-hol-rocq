(** Complete positivity telescopes retain exactly one kind and domain
    per source binder; this is independent of semantic frame assumptions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import NestedPosDeriv.
Unset Implicit Arguments.
Module NestedTelescopeLengths.
Import NestedPositivity.
Definition Lengths j:=match j with
  |tele prog base nf offset cur kinds fields res=>length kinds=nf /\length fields=nf
  |_=>True end.
Theorem lengths:forall ops env ctx j ts,PosD ops env ctx j ts->Lengths j.
Proof.
  intros ops env ctx j ts deriv;induction deriv;cbn[Lengths];try exact I.
  - split;reflexivity.
  - destruct IHderiv2;cbn[length];split;congruence.
Qed.
End NestedTelescopeLengths.
Print Assumptions NestedTelescopeLengths.lengths.
