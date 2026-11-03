(** Actual indexed LFP constructor decoding and induction on the disjoint
    union used by the graph recursor. Positive payloads have unique
    constructor/field decoding; Prop elimination needs its separate source
    counting/subsingleton guard and is not assumed injective here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple TaggedSum TupleTower UnionRec
  Syntax Denotes Semantics HoleMono IndexedCtor IndexedCtorAccess.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorDecoding.
Section Decoding.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)
  (w k:nat)(u:nat->nat)(indices:nat->V)(frame:(nat->V)->nat->V)(fields results:nat->list(list Expr)).
Local Abbreviation op:=(IndexedConstructors.operator C M H cval env phi w u indices frame fields results).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results).
Definition majors:=UnionRecursion.unionSet C M k indices carrier.
Definition Fit x m i j xs:=j<length(fields m) /\
  HoleMonotonicity.SpineFit cval env phi(frame x)(nth j(fields m)[])xs /\
  IndexedConstructors.indexValue C M H cval env phi(u m)(HoleMonotonicity.consList xs(frame x))(nth j(results m)[])=i.
Definition Dec v(e:nat*(nat*list V)):=fst e<k /\ exists i,i ∈ indices(fst e) /\
  Fit carrier(fst e)i(fst(snd e))(snd(snd e)) /\
  v=UnionRecursion.tagged C M(fst e)i(IndexedConstructors.injection C M w(fst(snd e))(snd(snd e))).
Hypothesis closed:exists x,Tuples.IsClosedTuple C M w k indices op x.
Hypothesis mono:Tuples.MonoTuple C M w k indices op.
Hypothesis maps:Tuples.MapsTuple C M w k indices op.
Theorem cover:forall v,v ∈ majors->exists e,Dec v e.
Proof.
  intros v hv;apply(UnionRecursion.mem_unionSet C M H)in hv as[m[hm[i[hi[x[hx hv]]]]]].
  unfold IndexedConstructors.carrier in hx;rewrite <-(Tuples.app_lfpTuple_eq C M H w k indices op closed mono maps m i hm hi)in hx.
  rewrite(IndexedConstructors.operator_fibre C M H cval env phi w u indices frame fields results _ m i hi)in hx.
  apply(IndexedConstructors.blockFibre_members C M H)in hx as[j[fs[xs[hfs[hfit[hidx hx]]]]]].
  exists(m,(j,xs));split;[exact hm|exists i;split;[exact hi|split;[|rewrite hx in hv;exact hv]]].
  change(Fit carrier m i j xs);unfold Fit;split;[apply nth_error_Some;rewrite hfs;discriminate|split;[rewrite(nth_error_nth(fields m)j [] hfs);exact hfit|exact hidx]].
Qed.
Theorem dec_mem:forall v e,Dec v e->v ∈ majors.
Proof.
  intros v[m[j xs]][hm[i[hi[[hj[hfit hidx]]->]]]];apply(UnionRecursion.tagged_mem C M H);[exact hm|exact hi|].
  apply(IndexedConstructors.constructor_mem_carrier C M H cval env phi w k u indices frame fields results closed mono maps m i j(nth j(fields m)[])xs);
    [exact hm|exact hi|apply nth_error_nth';exact hj|exact hfit|exact hidx].
Qed.
Lemma injection_inj:forall j j' xs xs',w<>0->
  IndexedConstructors.injection C M w j xs=IndexedConstructors.injection C M w j' xs'->j=j' /\ xs=xs'.
Proof.
  intros j j' xs xs' hw he;destruct w;[contradiction|].
  apply(TaggedSums.inj_inj C M H)in he as[hj hx];apply(TupleTowers.mkTower_inj C M H)in hx.
  split;[exact hj|apply app_inv_tail in hx;exact hx].
Qed.
Theorem unique_positive:forall v e e',w<>0->Dec v e->Dec v e'->e=e'.
Proof.
  intros v[m[j xs]][m'[j' xs']]hw[hm[i[hi[hfit he]]]][hm'[i'[hi'[hfit' he']]]].
  cbn[fst snd]in he,he';rewrite he in he';apply(UnionRecursion.tagged_inj C M H)in he' as[hmm[hii hinj]].
  destruct(injection_inj j j' xs xs' hw hinj)as[hj hxs];subst;reflexivity.
Qed.
Definition restricted(pred:V->Prop):=Tuples.sepTuple C M w k indices op
  (fun m i x=>pred(UnionRecursion.tagged C M m i x)).
Theorem induction:forall pred:V->Prop,
  (forall m i j xs,m<k->i ∈ indices m->Fit(restricted pred)m i j xs->
    pred(UnionRecursion.tagged C M m i(IndexedConstructors.injection C M w j xs)))->
  forall v,v ∈ majors->pred v.
Proof.
  intros pred hs v hv;apply(UnionRecursion.mem_unionSet C M H)in hv as[m[hm[i[hi[x[hx ->]]]]]].
  apply(Tuples.lfpTuple_induction C M H w k indices op closed mono maps(fun m i x=>pred(UnionRecursion.tagged C M m i x)));[|exact hm|exact hi|exact hx].
  intros q hq idx hidx z hz;rewrite(IndexedConstructors.operator_fibre C M H cval env phi w u indices frame fields results _ q idx hidx)in hz.
  apply(IndexedConstructors.blockFibre_members C M H)in hz as[j[fs[xs[hfs[hfit[he ->]]]]]].
  apply(hs q idx j xs hq hidx);split;[apply nth_error_Some;rewrite hfs;discriminate|].
  split;[rewrite(nth_error_nth(fields q)j [] hfs);exact hfit|exact he].
Qed.
Theorem restricted_member:forall pred m i x,m<k->i ∈ indices m->x ∈ P.app C M(restricted pred m)i->
  UnionRecursion.tagged C M m i x ∈ majors /\ pred(UnionRecursion.tagged C M m i x).
Proof.
  intros pred m i x hm hi hx;apply(Tuples.mem_app_sepTuple_imp C M H)in hx;[|exact hi].
  destruct hx as[hx hp];split;[apply(UnionRecursion.tagged_mem C M H);assumption|exact hp].
Qed.
End Decoding.
End ConstructorDecoding.
Print Assumptions ConstructorDecoding.induction.
Print Assumptions ConstructorDecoding.unique_positive.
