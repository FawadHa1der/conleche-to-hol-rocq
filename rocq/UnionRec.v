(** SetModel/UnionRec.lean: the actual set of tagged values of a finite
    tuple of indexed families. The class/index tags remain injective even
    when the family's payload universe is Prop. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Omega TaggedSum.
Unset Implicit Arguments.
Module UnionRecursion.
Section Union.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Definition tagged c i x:=P.kpair C(Ordinals.vnat C M c)(P.kpair C i x).
Theorem tagged_inj:forall c c' i i' x x',tagged c i x=tagged c' i' x'->c=c' /\ i=i' /\ x=x'.
Proof.
  intros c c' i i' x x' he;apply(P.kpair_inj H)in he as[hc he];apply(P.kpair_inj H)in he as[hi hx];
    split;[apply(Ordinals.vnat_inj M H);exact hc|auto].
Qed.
Definition unionSet k(is x:nat->V):=P.sigmaPairs C
  (P.sep C M(Ordinals.omega C M)(fun c=>exists n,n<k /\ c=Ordinals.vnat C M n))
  (TaggedSums.natFibre C M(fun c=>P.sigmaPairs C(is c)(fun i=>P.app C M(x c)i))).
Theorem mem_unionSet:forall k is x v,v ∈ unionSet k is x <->
  exists c,c<k /\ exists i,i ∈ is c /\ exists a,a ∈ P.app C M(x c)i /\ v=tagged c i a.
Proof.
  intros k is x v;unfold unionSet;rewrite(P.mem_sigmaPairs H);split.
  - intros[t[p[ht[hp hv]]]];apply(P.mem_sep M H)in ht as[ht[c[hc ->]]].
    rewrite(TaggedSums.natFibre_vnat C M H)in hp;apply(P.mem_sigmaPairs H)in hp as[i[a[hi[ha hp]]]];subst p.
    exists c;split;[exact hc|exists i;split;[exact hi|exists a;auto]].
  - intros[c[hc[i[hi[a[ha hv]]]]]];exists(Ordinals.vnat C M c),(P.kpair C i a);split.
    + apply(P.mem_sep M H);split;[apply(Ordinals.vnat_mem_omega M H)|exists c;auto].
    + split;[rewrite(TaggedSums.natFibre_vnat C M H);apply(P.mem_sigmaPairs H);exists i,a;auto|exact hv].
Qed.
Theorem tagged_mem:forall k is x c i a,c<k->i ∈ is c->a ∈ P.app C M(x c)i->tagged c i a ∈ unionSet k is x.
Proof. intros k is x c i a hc hi ha;apply mem_unionSet;exists c;split;[exact hc|exists i;split;[exact hi|exists a;auto]]. Qed.
Theorem unionSet_mono:forall k is x y,Tuples.TupleLe C M k is x y->Families.Subset C(unionSet k is x)(unionSet k is y).
Proof.
  intros k is x y hxy v hv;apply mem_unionSet in hv as[c[hc[i[hi[a[ha ->]]]]]];apply tagged_mem;[exact hc|exact hi|exact(hxy c hc i hi a ha)].
Qed.
End Union.
End UnionRecursion.
Print Assumptions UnionRecursion.mem_unionSet.
