(** SetModel/NestRec.lean: induction over the true carriers of several
    nested classes. The strengthened predicate preserves the SAME fitting
    constructor spine across admissible frames, including at Prop. Each
    recursive call is classified as own, parameter, or deeper-class.
    This generic construction must be instantiated from accepted source
    positivity and stored clauses; no such installation is assumed here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Omega TaggedSum UnionRec NestedClause.
Unset Implicit Arguments.
Module NestedRecursion.
Module N:=NestedClause.
Record Decoding(V:Type):Type:={
  decClass:nat;
  decMember:nat;
  decIndex:V;
  decCtor:nat;
  decFields:list V
}.
Arguments decClass {V} _.
Arguments decMember {V} _.
Arguments decIndex {V} _.
Arguments decCtor {V} _.
Arguments decFields {V} _.
Section Representation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V).
Definition tagged b c t x:=P.kpair C(Ordinals.vnat C M b)(UnionRecursion.tagged C M c t x).
Definition addOwn(G:nat->nat->V->V->Prop)b k(is Y:nat->V):nat->nat->V->V->Prop:=
  fun b' c t y=>G b' c t y \/(b'=b /\ c<k /\ P.mem C t(is c) /\ P.mem C y(P.app C M(Y c)t)).
Context(H:P.Laws C).
Theorem tagged_inj:forall b c t x b' c' t' x',tagged b c t x=tagged b' c' t' x'->
  b=b' /\c=c' /\t=t' /\x=x'.
Proof.
  intros b c t x b' c' t' x' he;apply(P.kpair_inj H)in he as[hb he].
  apply(Ordinals.vnat_inj M H)in hb;apply(UnionRecursion.tagged_inj C M H)in he;auto.
Qed.
End Representation.
Section Kit.
Context{V F:Type}(C:P.Ops V)(M:P.Meta V).
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Record Kit:Type:={
  classCount:nat;
  clause:nat->N.Clause V F;
  trueFrame:nat->F;
  depth:nat->nat;
  depthBound:nat;
  depths:forall b,b<classCount->depth b<depthBound;
  admissible:nat->(nat->nat->V->V->Prop)->F->Prop;
  predecessors:Decoding V->V;
  clause_ok:forall b,b<classCount->forall G rho,admissible b G rho->N.OkAt C M(clause b)rho;
  transfer:forall b,b<classCount->forall G,
    (forall b' c t y,G b' c t y->y ∈ P.app C M(N.carrier C M(clause b')(trueFrame b')c)t)->
    forall rho,admissible b G rho->forall Y,
    Tuples.InTupleSpace C M(N.level(clause b))(N.width(clause b))(N.indices(clause b))Y->
    Tuples.TupleLe C M(N.width(clause b))(N.indices(clause b))Y(N.carrier C M(clause b)(trueFrame b))->
    forall t c j fs,c<N.width(clause b)->N.fits(clause b)rho Y t c j fs->
      N.fits(clause b)(trueFrame b)(N.carrier C M(clause b)(trueFrame b))t c j fs;
  calls:forall b,b<classCount->forall G rho,admissible b G rho->forall Y,
    Tuples.InTupleSpace C M(N.level(clause b))(N.width(clause b))(N.indices(clause b))Y->
    forall c t j fs,c<N.width(clause b)->t ∈ N.indices(clause b)c->N.fits(clause b)rho Y t c j fs->
    forall u,u ∈ predecessors(Build_Decoding V b c t j fs)->
    exists b' c' t' y,b'<classCount /\c'<N.width(clause b') /\t' ∈ N.indices(clause b')c' /\
      u=tagged C M b' c' t' y /\
      ((b'=b /\y ∈ P.app C M(Y c')t') \/G b' c' t' y \/
        (depth b<depth b' /\exists rho',
          admissible b'(addOwn C M G b(N.width(clause b))(N.indices(clause b))Y)rho' /\
          y ∈ P.app C M(N.carrier C M(clause b')rho' c')t'));
  top:forall b,b<classCount->forall G,
    (forall b' c t y,b'<classCount->depth b'<depth b->c<N.width(clause b')->
      t ∈ N.indices(clause b')c->y ∈ P.app C M(N.carrier C M(clause b')(trueFrame b')c)t->G b' c t y)->
    admissible b G(trueFrame b)
}.
Variable K:Kit.
Definition trueCarrier b:=N.carrier C M(clause K b)(trueFrame K b).
Definition universe:=P.sigmaPairs C
  (P.sep C M(Ordinals.omega C M)(fun a=>exists n,n<classCount K /\a=Ordinals.vnat C M n))
  (TaggedSums.natFibre C M(fun b=>UnionRecursion.unionSet C M(N.width(clause K b))(N.indices(clause K b))(trueCarrier b))).
Definition Dec u d:=decClass d<classCount K /\decMember d<N.width(clause K(decClass d)) /\
  decIndex d ∈ N.indices(clause K(decClass d))(decMember d) /\
  N.fits(clause K(decClass d))(trueFrame K(decClass d))(trueCarrier(decClass d))
    (decIndex d)(decMember d)(decCtor d)(decFields d) /\
  u=tagged C M(decClass d)(decMember d)(decIndex d)(N.injection(clause K(decClass d))(decMember d)(decCtor d)(decFields d)).
Definition Good(P:V->Prop)b c t y:=y ∈ P.app C M(trueCarrier b c)t /\ P(tagged C M b c t y).
Context(H:P.Laws C).
Theorem mem_universe:forall u,u ∈ universe<->exists b c t x,
  b<classCount K /\c<N.width(clause K b) /\t ∈ N.indices(clause K b)c /\
  x ∈ P.app C M(trueCarrier b c)t /\u=tagged C M b c t x.
Proof.
  intro u;unfold universe;rewrite(P.mem_sigmaPairs H);split.
  - intros[a[p[ha[hp ->]]]];apply(P.mem_sep M H)in ha as[_[b[hb ->]]].
    rewrite(TaggedSums.natFibre_vnat C M H)in hp;
      apply(UnionRecursion.mem_unionSet C M H)in hp as[c[hc[t[ht[x[hx ->]]]]]].
    exists b,c,t,x;auto.
  - intros[b[c[t[x[hb[hc[ht[hx ->]]]]]]]];exists(Ordinals.vnat C M b),(UnionRecursion.tagged C M c t x);split.
    + apply(P.mem_sep M H);split;[apply(Ordinals.vnat_mem_omega M H)|exists b;auto].
    + split;[rewrite(TaggedSums.natFibre_vnat C M H);apply(UnionRecursion.tagged_mem C M H);assumption|reflexivity].
Qed.
Theorem tagged_mem:forall b c t x,b<classCount K->c<N.width(clause K b)->t ∈ N.indices(clause K b)c->
  x ∈ P.app C M(trueCarrier b c)t->tagged C M b c t x ∈ universe.
Proof. intros b c t x hb hc ht hx;apply mem_universe;exists b,c,t,x;auto. Qed.
Theorem true_ok:forall b,b<classCount K->N.OkAt C M(clause K b)(trueFrame K b).
Proof. intros b hb;apply(clause_ok K b hb(fun _ _ _ _=>True));apply(top K b hb);auto. Qed.
Variable P:V->Prop.
Hypothesis step:forall u,u ∈ universe->(exists d,Dec u d /\forall j,j ∈ predecessors K d->P j)->P u.
Lemma claim_step:forall b,b<classCount K->
  (forall b',b'<classCount K->depth K b<depth K b'->forall G,
    (forall b'' c t y,G b'' c t y->Good P b'' c t y)->forall rho,admissible K b' G rho->
    forall c,c<N.width(clause K b')->forall t,t ∈ N.indices(clause K b')c->forall y,
    y ∈ P.app C M(N.carrier C M(clause K b')rho c)t->Good P b' c t y)->
  forall G,(forall b' c t y,G b' c t y->Good P b' c t y)->forall rho,admissible K b G rho->
  forall c,c<N.width(clause K b)->forall t,t ∈ N.indices(clause K b)c->forall y,
  y ∈ P.app C M(N.carrier C M(clause K b)rho c)t->Good P b c t y.
Proof.
  intros b hb ih G hG rho hrho;pose proof(clause_ok K b hb G rho hrho)as hok.
  apply(N.induction C M(clause K b)H rho hok(Good P b)).
  intros c hc t ht j fs hf.
  set(Y:=Tuples.sepTuple C M(N.level(clause K b))(N.width(clause K b))(N.indices(clause K b))
    (N.operator(clause K b)rho)(Good P b)).
  assert(hY:Tuples.InTupleSpace C M(N.level(clause K b))(N.width(clause K b))(N.indices(clause K b))Y)
    by(apply(Tuples.sepTuple_mem C M H)).
  assert(hgood:forall c',c'<N.width(clause K b)->forall t',t' ∈ N.indices(clause K b)c'->forall y,
    y ∈ P.app C M(Y c')t'->Good P b c' t' y).
  { intros c' hc' t' ht' y hy;exact(proj2(Tuples.mem_app_sepTuple_imp C M H _ _ _ _ _ c' t' y ht' hy)). }
  assert(hle:Tuples.TupleLe C M(N.width(clause K b))(N.indices(clause K b))Y(trueCarrier b)).
  { intros c' hc' t' ht' y hy;exact(proj1(hgood c' hc' t' ht' y hy)). }
  assert(hfit:N.fits(clause K b)(trueFrame K b)(trueCarrier b)t c j fs).
  { apply(transfer K b hb G(fun b' c' t' y hy=>proj1(hG b' c' t' y hy))rho hrho Y hY hle t c j fs hc);exact hf. }
  assert(hmem:N.injection(clause K b)c j fs ∈ P.app C M(trueCarrier b c)t).
  { exact(N.injection_mem C M(clause K b)H(trueFrame K b)(true_ok b hb)c hc t ht j fs hfit). }
  split;[exact hmem|apply step;[exact(tagged_mem b c t _ hb hc ht hmem)|]].
  exists(Build_Decoding V b c t j fs);split;[unfold Dec;cbn;auto|].
  intros u hu;destruct(calls K b hb G rho hrho Y hY c t j fs hc ht hf u hu)
    as[b'[c'[t'[y[hb'[hc'[ht'[->[[he hy]|[hparam|[hd[rho'[hr' hy]]]]]]]]]]]]].
  - subst b';exact(proj2(hgood c' hc' t' ht' y hy)).
  - exact(proj2(hG b' c' t' y hparam)).
  - assert(hparams:forall b'' c'' t'' y'',
      addOwn C M G b(N.width(clause K b))(N.indices(clause K b))Y b'' c'' t'' y''->Good P b'' c'' t'' y'').
    { intros b'' c'' t'' y''[hparam|[he[hc''[ht'' hy'']]]];[exact(hG b'' c'' t'' y'' hparam)|].
      subst b'';exact(hgood c'' hc'' t'' ht'' y'' hy''). }
    exact(proj2(ih b' hb' hd(addOwn C M G b(N.width(clause K b))(N.indices(clause K b))Y)
      hparams rho' hr' c' hc' t' ht' y hy)).
Qed.
Theorem claim:forall b,b<classCount K->forall G,
  (forall b' c t y,G b' c t y->Good P b' c t y)->forall rho,admissible K b G rho->
  forall c,c<N.width(clause K b)->forall t,t ∈ N.indices(clause K b)c->forall y,
  y ∈ P.app C M(N.carrier C M(clause K b)rho c)t->Good P b c t y.
Proof.
  assert(h:forall n b,b<classCount K->depthBound K-depth K b<=n->forall G,
    (forall b' c t y,G b' c t y->Good P b' c t y)->forall rho,admissible K b G rho->
    forall c,c<N.width(clause K b)->forall t,t ∈ N.indices(clause K b)c->forall y,
    y ∈ P.app C M(N.carrier C M(clause K b)rho c)t->Good P b c t y).
  { induction n as[|n ih];intros b hb hn.
    - pose proof(depths K b hb);lia.
    - apply(claim_step b hb);intros b' hb' hd;apply(ih b' hb');pose proof(depths K b' hb');lia. }
  intros b hb;exact(h _ b hb(Nat.le_refl _)).
Qed.
Theorem top_good:forall b,b<classCount K->forall c,c<N.width(clause K b)->forall t,
  t ∈ N.indices(clause K b)c->forall y,y ∈ P.app C M(trueCarrier b c)t->Good P b c t y.
Proof.
  assert(h:forall n b,b<classCount K->depth K b<=n->forall c,c<N.width(clause K b)->forall t,
    t ∈ N.indices(clause K b)c->forall y,y ∈ P.app C M(trueCarrier b c)t->Good P b c t y).
  { induction n as[|n ih];intros b hb hn;
      apply(claim b hb(fun b' c t y=>b'<classCount K /\depth K b'<depth K b /\
        c<N.width(clause K b') /\t ∈ N.indices(clause K b')c /\y ∈ P.app C M(trueCarrier b' c)t)).
    - intros b' c t y[hb'[hd rest]];lia.
    - apply(top K b hb);auto.
    - intros b' c t y[hb'[hd[hc[ht hy]]]];exact(ih b' hb' ltac:(lia)c hc t ht y hy).
    - apply(top K b hb);auto. }
  intros b hb;exact(h _ b hb(Nat.le_refl _)).
Qed.
Theorem induction:forall u,u ∈ universe->P u.
Proof. intros u hu;apply mem_universe in hu as[b[c[t[x[hb[hc[ht[hx ->]]]]]]]];exact(proj2(top_good b hb c hc t ht x hx)). Qed.
End Kit.
End NestedRecursion.
Print Assumptions NestedRecursion.induction.
