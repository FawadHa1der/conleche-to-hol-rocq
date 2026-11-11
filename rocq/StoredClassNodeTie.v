(** TargetNodePres.cls_eq: transport class data along semantic node
    identities. A shared name alone is insufficient: the selected datum,
    universe valuation, frame and member must be the same. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax StoredLfpDatum
  StoredNestedClause StoredClassFamily NestedClause.
Unset Implicit Arguments.
Module StoredClassNodeTie.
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
Hypothesis same_levels:forall c b,c<count->related c b->psi c=nodePsi b.
Hypothesis same_frame:forall c b,c<count->related c b->frame c=nodeFrame b.
Hypothesis same_member:forall c b,c<count->related c b->member c=component c b.
Hypothesis guarded:forall c b,c<count->related c b->guard c.
Theorem indices:forall c b,c<count->related c b->
  StoredClassFamily.indices C M H datum psi frame member guard c=
    NestedClause.indices(clause b)(component c b).
Proof.
  intros c b hc rel;rewrite(StoredClassFamily.guarded C M H datum psi frame member guard c(guarded c b hc rel)).
  rewrite(same_datum c b hc rel),(same_levels c b hc rel),(same_frame c b hc rel),(same_member c b hc rel);reflexivity.
Qed.
Theorem carrier:forall c b,c<count->related c b->
  StoredClassFamily.carrier C M H datum psi frame member c=
    NestedClause.carrier C M(clause b)(nodeFrame b)(component c b).
Proof.
  intros c b hc rel;unfold StoredClassFamily.carrier.
  rewrite(same_datum c b hc rel),(same_levels c b hc rel),(same_frame c b hc rel),(same_member c b hc rel);reflexivity.
Qed.
Theorem injection:forall c b,c<count->related c b->forall j fs,
  StoredClassFamily.injection datum psi member c j fs=NestedClause.injection(clause b)(component c b)j fs.
Proof.
  intros c b hc rel j fs;unfold StoredClassFamily.injection.
  rewrite(same_datum c b hc rel),(same_levels c b hc rel),(same_member c b hc rel);reflexivity.
Qed.
Theorem fitted:forall c b,c<count->related c b->forall t j fs,
  StoredClassFamily.fitted C M H datum psi frame member c t j fs<->
    NestedClause.fits(clause b)(nodeFrame b)(NestedClause.carrier C M(clause b)(nodeFrame b))t(component c b)j fs.
Proof.
  intros c b hc rel t j fs;unfold StoredClassFamily.fitted,StoredClassFamily.fits.
  rewrite(same_datum c b hc rel),(same_levels c b hc rel),(same_frame c b hc rel),(same_member c b hc rel);reflexivity.
Qed.
End Tie.
End StoredClassNodeTie.
Print Assumptions StoredClassNodeTie.fitted.
