(** TargetNestKit: a recorded LFP datum supplies the class clause at its
    own parameter frame. Pinning the index sets uses the actual N2
    equality; all operator laws come from the constructed stored clause. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Tuple Access
  StoredLfpDatum StoredLfpAccess NestedClause.
Unset Implicit Arguments.
Module StoredNestedClause.
Section Clause.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variable datum:StoredLfpDatum.Data V.
Definition clause psi(indexSets:nat->V):NestedClause.Clause V(nat->V):={|
  NestedClause.level:=StoredLfpDatum.level datum psi;
  NestedClause.width:=StoredLfpDatum.width datum;
  NestedClause.indices:=indexSets;
  NestedClause.operator:=StoredLfpDatum.operator datum psi;
  NestedClause.fits:=StoredLfpDatum.Fits C M H datum psi;
  NestedClause.injection:=StoredLfpDatum.injection datum psi
|}.
Theorem carrier:forall psi rho indexSets,StoredLfpDatum.indices C M H datum psi rho=indexSets->
  NestedClause.carrier C M(clause psi indexSets)rho=StoredLfpDatum.carrier C M H datum psi rho.
Proof. intros psi rho indexSets <-;reflexivity. Qed.
Variables(cval:Name->(Name->nat)->V).
Hypothesis stored:StoredLfpDatum.Clause C M H datum cval.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem valid:forall psi rho indexSets,
  StoredLfpDatum.ParameterSat C M H datum psi rho->
  (forall c,c<StoredLfpDatum.width datum->StoredLfpDatum.indices C M H datum psi rho c=indexSets c)->
  NestedClause.OkAt C M(clause psi indexSets)rho.
Proof.
  intros psi rho indexSets satisfied equal.
  assert(space:forall X,Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)indexSets X<->
    Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
      (StoredLfpDatum.indices C M H datum psi rho)X).
  { intro X;split;intros typed c bound;[rewrite equal|rewrite <-equal];[exact(typed c bound)|exact bound|exact(typed c bound)|exact bound]. }
  assert(order:forall X Y,Tuples.TupleLe C M(StoredLfpDatum.width datum)indexSets X Y<->
    Tuples.TupleLe C M(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi rho)X Y).
  { intros X Y;split;intros le c bound;[rewrite equal|rewrite <-equal];[exact(le c bound)|exact bound|exact(le c bound)|exact bound]. }
  constructor;cbn[clause NestedClause.level NestedClause.width NestedClause.indices NestedClause.operator NestedClause.fits NestedClause.injection].
  - intros X Y x y xy;apply order;apply(StoredLfpAccess.monotone C M H datum cval stored psi rho satisfied);
      [apply space;exact x|apply space;exact y|apply order;exact xy].
  - intros X typed;apply space;apply(StoredLfpDatum.maps C M H datum cval stored psi rho satisfied);apply space;exact typed.
  - destruct(StoredLfpAccess.closed C M H datum cval stored TupleExt TreeMeta psi rho satisfied)as[L[typed closed]].
    exists L;split;[apply space;exact typed|apply order;exact closed].
  - intros X typed c bound t index x.
    apply(StoredLfpDatum.fibre C M H datum cval stored psi rho satisfied X);[apply space;exact typed|exact bound|rewrite equal;assumption].
Qed.
End Clause.
End StoredNestedClause.
Print Assumptions StoredNestedClause.valid.
