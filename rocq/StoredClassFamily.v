(** The semantic recursor-class rows in TargetClasses.lean. Each class
    uses its selected stored datum, level valuation, parameter frame and
    member. Only the index set is guarded; the carrier and fits retain
    their actual stored definitions, including proof-valued payloads. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Tuple Access StoredLfpDatum
  StoredNestedClause NestedClause.
Unset Implicit Arguments.
Module StoredClassFamily.
Section Classes.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(datum:nat->StoredLfpDatum.Data V)(psi:nat->Name->nat)
  (frame:nat->nat->V)(member:nat->nat)(guard:nat->Prop).
Definition indices c:=if P.decide M(guard c)then
  StoredLfpDatum.indices C M H(datum c)(psi c)(frame c)(member c)else P.empty C M.
Definition carrier c:=StoredLfpDatum.carrier C M H(datum c)(psi c)(frame c)(member c).
Definition injection c:=StoredLfpDatum.injection(datum c)(psi c)(member c).
Definition fits c:=StoredLfpDatum.Fits C M H(datum c)(psi c)(frame c)
  (StoredLfpDatum.carrier C M H(datum c)(psi c)(frame c)).
Definition fitted c t j fs:=fits c t(member c)j fs.
Theorem guarded:forall c,guard c->indices c=
  StoredLfpDatum.indices C M H(datum c)(psi c)(frame c)(member c).
Proof. intros c hg;unfold indices;destruct(P.decide M(guard c));[reflexivity|contradiction]. Qed.
Theorem unguarded:forall c,~guard c->indices c=P.empty C M.
Proof. intros c hg;unfold indices;destruct(P.decide M(guard c));[contradiction|reflexivity]. Qed.
Theorem index_member:forall c t,P.mem C t(indices c)->guard c /\
  P.mem C t(StoredLfpDatum.indices C M H(datum c)(psi c)(frame c)(member c)).
Proof.
  intros c t ht;unfold indices in ht;destruct(P.decide M(guard c))as[hg|hg];
    [split;assumption|exact(False_rect _ (P.not_mem_empty M H t ht))].
Qed.
Theorem constructor_bound:forall c t j fs,fitted c t j fs->j<StoredLfpDatum.constructorCount(datum c)(member c).
Proof. intros c t j fs fit;exact(proj1 fit). Qed.
Variables(cval:Name->(Name->nat)->V)(count:nat).
Hypothesis stored:forall c,c<count->StoredLfpDatum.Clause C M H(datum c)cval.
Hypothesis bounded:forall c,c<count->member c<StoredLfpDatum.width(datum c).
Hypothesis parameters:forall c,c<count->guard c->StoredLfpDatum.ParameterSat C M H(datum c)(psi c)(frame c).
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem injection_mem:forall c t j fs,c<count->P.mem C t(indices c)->fitted c t j fs->
  P.mem C(injection c j fs)(P.app C M(carrier c)t).
Proof.
  intros c t j fs hc ht fit;destruct(index_member c t ht)as[hg ht'];
    unfold injection,carrier.
  exact(NestedClause.injection_mem C M
    (StoredNestedClause.clause C M H(datum c)(psi c)(StoredLfpDatum.indices C M H(datum c)(psi c)(frame c)))
    H(frame c)
    (StoredNestedClause.valid C M H(datum c)cval(stored c hc)TupleExt TreeMeta
      (psi c)(frame c)_(parameters c hc hg)(fun _ _=>eq_refl))
    (member c)(bounded c hc)t ht' j fs fit).
Qed.
End Classes.
End StoredClassFamily.
Print Assumptions StoredClassFamily.injection_mem.
