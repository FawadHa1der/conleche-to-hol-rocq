(** The simultaneous substitution valuation is exactly the stored datum's
    candidate hole frame. Canonical member order is recovered by name,
    while the actual reached group may use another order. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockPositivity OpenTyping HoleMono SourceFrame FormerReplacementReading StoredLfpDatum
  StoredGroupCoordinates StoredGroupValues NestedPosDeriv NestedGroupSubstitution
  NestedGroupValuation NestedSubstitutionReading NestedFrameFields.
Import ListNotations.
Unset Implicit Arguments.
Module StoredGroupValuation.
Section Values.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(datum:StoredLfpDatum.Data V).
Definition named psi params X c:=StoredLfpDatum.holeValue C M H datum psi params X(StoredGroupCoordinates.index datum c).
Lemma canonical:forall psi params X,
  NoDup(StoredLfpDatum.names datum)->length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum->
  map(named psi params X)(StoredLfpDatum.names datum)=
    map(StoredLfpDatum.holeValue C M H datum psi params X)(seq 0(StoredLfpDatum.members datum)).
Proof.
  intros psi params X unique count.
  rewrite <-(FormerReplacementReading.map_seq_nth Name(StoredLfpDatum.names datum)NAnon)at 1.
  rewrite map_map,count;apply map_ext_in;intros i inside;apply in_seq in inside.
  unfold named,StoredGroupCoordinates.index.
  rewrite StoredGroupCoordinates.find_nth by(assumption||lia);reflexivity.
Qed.
Lemma group:forall psi grp params X,
  NestedGroupValuation.groupValues(named psi params X)grp=StoredGroupValues.values C M H datum psi grp params X.
Proof. intros;unfold NestedGroupValuation.groupValues,StoredGroupValues.values,StoredGroupCoordinates.coordinates;rewrite map_map;reflexivity. Qed.
Theorem frame:forall hi psi grp ds rho base X,
  NoDup(StoredLfpDatum.names datum)->length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum->
  (forall c,In c(StoredLfpDatum.names datum)->In c(map fst grp))->Forall(SourceFrame.Frame hi)ds->
  let params:=HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi hi rho ds)base in
  NestedFrameFields.sourceFrame cval env phi ds
    (NestedGroupSubstitution.reorder(StoredLfpDatum.names datum)(map fst grp)(NestedPositivity.grpHoles hi grp))
    (hi+length grp)(HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp params X)rho)base=
    StoredLfpDatum.frame C M H datum psi params X.
Proof.
  intros hi psi grp ds rho base X unique count members frames params;rewrite <-group.
  rewrite NestedGroupValuation.source_frame by assumption;rewrite canonical by assumption;reflexivity.
Qed.
End Values.
End StoredGroupValuation.
Print Assumptions StoredGroupValuation.frame.
