(** Pinning a stored clause at a node's true indices preserves each
    actual member carrier whenever admission proves bounded index
    agreement. No equality of the unused components is required. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple StoredLfpDatum StoredNestedClause NestedClause.
Unset Implicit Arguments.
Module StoredPinnedCarrier.
Section Carrier.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Theorem equal:forall(datum:StoredLfpDatum.Data V)psi rho indexSets,
  (forall m,m<StoredLfpDatum.width datum->StoredLfpDatum.indices C M H datum psi rho m=indexSets m)->
  forall m,m<StoredLfpDatum.width datum->
  NestedClause.carrier C M(StoredNestedClause.clause C M H datum psi indexSets)rho m=
    StoredLfpDatum.carrier C M H datum psi rho m.
Proof.
  intros datum psi rho indexSets same m bound.
  unfold NestedClause.carrier,StoredNestedClause.clause,StoredLfpDatum.carrier;cbn.
  apply(Tuples.lfpTuple_congr C M H);[intros n hn;symmetry;apply same;exact hn|intros;reflexivity|exact bound].
Qed.
End Carrier.
End StoredPinnedCarrier.
Print Assumptions StoredPinnedCarrier.equal.
