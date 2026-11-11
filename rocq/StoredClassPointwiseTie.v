(** Class/node identities from pointwise universe agreement. The
    constructed stored syntax and clause derive carrier, injection and
    fitting equality without equating whole Name-indexed valuations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax StoredLfpDatum
  StoredNestedClause StoredClassFamily NestedClause StoredLevelSyntax StoredUniverseReading StoredUniverseCarrier.
Unset Implicit Arguments.
Module StoredClassPointwiseTie.
Section Tie.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(datum:nat->StoredLfpDatum.Data V)(psi:nat->Name->nat)
  (frame:nat->nat->V)(member:nat->nat)(guard:nat->Prop)
  (nodeDatum:nat->StoredLfpDatum.Data V)(nodePsi:nat->Name->nat)
  (nodeFrame:nat->nat->V)(component:nat->nat->nat).
Definition clause b:=StoredNestedClause.clause C M H(nodeDatum b)(nodePsi b)
  (StoredLfpDatum.indices C M H(nodeDatum b)(nodePsi b)(nodeFrame b)).
Variables(count:nat)(related:nat->nat->Prop).
Hypothesis same_datum:forall c b,c<count->related c b->datum c=nodeDatum b.
Hypothesis same_levels:forall c b,c<count->related c b->forall n,psi c n=nodePsi b n.
Hypothesis same_frame:forall c b,c<count->related c b->frame c=nodeFrame b.
Hypothesis same_member:forall c b,c<count->related c b->member c=component c b.
Hypothesis guarded:forall c b,c<count->related c b->guard c.
Variable cval:Name->(Name->nat)->V.
Hypothesis stored:forall c b,c<count->related c b->StoredLfpDatum.Clause C M H(nodeDatum b)cval.
Hypothesis syntax:forall c b,c<count->related c b->StoredLevelSyntax.Holds(nodeDatum b).
Hypothesis values:forall c b,c<count->related c b->forall n phi theta,(forall p,phi p=theta p)->
  StoredLfpDatum.frozenValues(nodeDatum b)n phi=StoredLfpDatum.frozenValues(nodeDatum b)n theta.
Hypothesis parameters:forall c b,c<count->related c b->
  StoredLfpDatum.ParameterSat C M H(datum c)(psi c)(frame c) /\
  StoredLfpDatum.ParameterSat C M H(nodeDatum b)(nodePsi b)(nodeFrame b).
Hypothesis bounded:forall c b,c<count->related c b->component c b<StoredLfpDatum.width(nodeDatum b).
Theorem indices:forall c b,c<count->related c b->
  StoredClassFamily.indices C M H datum psi frame member guard c=
    NestedClause.indices(clause b)(component c b).
Proof.
  intros c b hc rel;rewrite(StoredClassFamily.guarded C M H datum psi frame member guard c(guarded c b hc rel)).
  rewrite(same_datum c b hc rel),(same_frame c b hc rel),(same_member c b hc rel).
  exact(StoredUniverseReading.indices C M H(nodeDatum b)(syntax c b hc rel)(values c b hc rel)
    (psi c)(nodePsi b)(same_levels c b hc rel)(nodeFrame b)(component c b)).
Qed.
Theorem carrier:forall c b,c<count->related c b->
  StoredClassFamily.carrier C M H datum psi frame member c=
    NestedClause.carrier C M(clause b)(nodeFrame b)(component c b).
Proof.
  intros c b hc rel;unfold StoredClassFamily.carrier.
  destruct(parameters c b hc rel)as[left right];rewrite(same_datum c b hc rel),(same_frame c b hc rel)in left.
  rewrite(same_datum c b hc rel),(same_frame c b hc rel),(same_member c b hc rel).
  exact(StoredUniverseCarrier.carrier C M H(nodeDatum b)cval(stored c b hc rel)(syntax c b hc rel)(values c b hc rel)
    (psi c)(nodePsi b)(same_levels c b hc rel)(nodeFrame b)left right(component c b)(bounded c b hc rel)).
Qed.
Theorem injection:forall c b,c<count->related c b->forall j fs,
  StoredClassFamily.injection datum psi member c j fs=NestedClause.injection(clause b)(component c b)j fs.
Proof.
  intros c b hc rel j fs;unfold StoredClassFamily.injection.
  rewrite(same_datum c b hc rel),(same_member c b hc rel).
  exact(StoredUniverseCarrier.injection C M H(nodeDatum b)cval(stored c b hc rel)(syntax c b hc rel)
    (psi c)(nodePsi b)(same_levels c b hc rel)(component c b)j fs).
Qed.
Theorem fitted:forall c b,c<count->related c b->forall t j fs,
  StoredClassFamily.fitted C M H datum psi frame member c t j fs<->
    NestedClause.fits(clause b)(nodeFrame b)(NestedClause.carrier C M(clause b)(nodeFrame b))t(component c b)j fs.
Proof.
  intros c b hc rel t j fs;unfold StoredClassFamily.fitted,StoredClassFamily.fits.
  destruct(parameters c b hc rel)as[left right];rewrite(same_datum c b hc rel),(same_frame c b hc rel)in left.
  rewrite(same_datum c b hc rel),(same_frame c b hc rel),(same_member c b hc rel).
  exact(StoredUniverseCarrier.fitted C M H(nodeDatum b)cval(stored c b hc rel)(syntax c b hc rel)(values c b hc rel)
    (psi c)(nodePsi b)(same_levels c b hc rel)(nodeFrame b)left right t(component c b)j fs).
Qed.
End Tie.
End StoredClassPointwiseTie.
Print Assumptions StoredClassPointwiseTie.fitted.
