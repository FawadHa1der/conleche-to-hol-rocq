(** The actual indexed LFP produces a graph recursor from its checked
    rule residues. Decodings, predecessor sets, motive bounds and steps are
    constructed here. Source call checking must still supply calls_from_fit,
    and source RHS typing supplies step_typed. Prop-to-Type elimination has
    a separate counting/subsingleton proof; this module covers Type payloads
    and all eliminations whose result lives in Prop. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple TaggedSum TupleTower UnionRec GraphRec
  Syntax Denotes Semantics SpineModel HoleMono IndexedCtor IndexedCtorAccess ConstructorDecoding IndexedFitMono.
Import ListNotations.
Unset Implicit Arguments.
Module IndexedGraphRecursion.
Section Recursor.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(w k:nat)(u:nat->nat)
  (indices:nat->V)(frame:(nat->V)->nat->V)(fields results:nat->list(list Expr))(accessBound:V).
Local Abbreviation op:=(IndexedConstructors.operator C M H cval env phi w u indices frame fields results).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results).
Local Abbreviation majors:=(UnionRecursion.unionSet C M k indices carrier).
Local Abbreviation dec:=(ConstructorDecoding.Dec C M H cval env phi w k u indices frame fields results).
Local Abbreviation restricted:=(ConstructorDecoding.restricted C M H cval env phi w k u indices frame fields results).
Hypothesis closed:exists x,Tuples.IsClosedTuple C M w k indices op x.
Hypothesis mono:Tuples.MonoTuple C M w k indices op.
Hypothesis maps:Tuples.MapsTuple C M w k indices op.
Hypothesis accessible:IndexedConstructorAccess.FitAcc C M H cval env phi w k u indices frame fields results accessBound.
Variables(outLevel:nat)(motives:nat->V)(indexArity:nat->nat)
  (calls:nat*(nat*list V)->V->Prop)(ihValues:nat*(nat*list V)->V->list V)
  (rhs:nat->nat->Expr)(prefix:list V)(base:nat->V).
Definition motive m i x:=SpineModel.apps(motives m)(TupleTowers.projList C M(indexArity m)i++[x]).
Definition bound z:=TaggedSums.natFibre C M
  (fun m=>motive m(P.sfst C M(P.ssnd C M z))(P.ssnd C M(P.ssnd C M z)))(P.sfst C M z).
Definition pred e:=P.sep C M majors(calls e).
Definition step(e:nat*(nat*list V))g:=interp cval env phi
  (HoleMonotonicity.consList(ihValues e g)(HoleMonotonicity.consList(prefix++snd(snd e))base))(rhs(fst e)(fst(snd e))).
Theorem bound_tagged:forall m i x,bound(UnionRecursion.tagged C M m i x)=motive m i x.
Proof.
  intros m i x;unfold bound,UnionRecursion.tagged;rewrite !(P.sfst_kpair M H),!(P.ssnd_kpair M H),!(P.sfst_kpair M H).
  apply(TaggedSums.natFibre_vnat C M H).
Qed.
Hypothesis motive_typed:forall m i x,m<k->i ∈ indices m->x ∈ P.app C M(carrier m)i->motive m i x ∈ typeU outLevel.
Hypothesis step_typed:forall z e,z ∈ majors->dec z e->forall g,
  g ∈ P.piSet C M(pred e)bound->step e g ∈ bound z.
Hypothesis calls_from_fit:forall P0:V->Prop,forall m i j xs,m<k->i ∈ indices m->
  ConstructorDecoding.Fit C M H cval env phi u frame fields results(restricted P0)m i j xs->
  forall v,v ∈ majors->calls(m,(j,xs))v->P0 v.
Hypothesis regime:outLevel=0 \/ w<>0.
Lemma pred_subset:forall z,z ∈ majors->forall e,dec z e->Families.Subset C(pred e)majors.
Proof. intros z hz e he v hv;apply(P.mem_sep M H)in hv;exact(proj1 hv). Qed.
Lemma bound_typed:forall z,z ∈ majors->bound z ∈ typeU outLevel.
Proof.
  intros z hz;apply(UnionRecursion.mem_unionSet C M H)in hz as[m[hm[i[hi[x[hx ->]]]]]];rewrite bound_tagged;exact(motive_typed m i x hm hi hx).
Qed.
Lemma graph_step_typed:forall z,z ∈ majors->forall e,dec z e->forall g,
  g ∈ P.piSet C M(pred e)(fun v=>P.app C M(GraphRecursion.gGraph C M outLevel majors dec pred bound step)v)->
  step e g ∈ bound z.
Proof.
  intros z hz e he g hg;apply(step_typed z e hz he g).
  eapply(GraphRecursion.piSet_mono C M H);[|exact hg].
  intros v hv y hy;exact(GraphRecursion.gGraph_mem_B C M H outLevel majors dec pred bound step bound_typed pred_subset
    v y(pred_subset z hz e he v hv)hy).
Qed.
Lemma decoding_unique:forall z,z ∈ majors->forall e e',dec z e->dec z e'->
  e=e' \/ forall y y',y ∈ bound z->y' ∈ bound z->y=y'.
Proof.
  intros z hz e e' he he';destruct regime as[hl|hw].
  - apply(GraphRecursion.huniq_of_prop C M H majors dec bound);[intros v hv;rewrite <-hl;apply bound_typed;exact hv|exact hz|exact he|exact he'].
  - left;exact(ConstructorDecoding.unique_positive C M H cval env phi w k u indices frame fields results closed mono maps z e e' hw he he').
Qed.
Lemma decoding_induction:forall P0:V->Prop,
  (forall z,z ∈ majors->(exists e,dec z e /\ forall v,v ∈ pred e->P0 v)->P0 z)->
  forall z,z ∈ majors->P0 z.
Proof.
  intros P0 hs;apply(ConstructorDecoding.induction C M H cval env phi w k u indices frame fields results closed mono maps P0).
  intros m i j xs hm hi hfit.
  assert(hcarrier:ConstructorDecoding.Fit C M H cval env phi u frame fields results carrier m i j xs).
  { exact(IndexedFitMonotonicity.fit_mono C M H cval env phi w k u indices frame fields results accessBound accessible
      (restricted P0)carrier(Tuples.sepTuple_mem C M H w k indices op _)(Tuples.lfpTuple_mem C M H w k indices op)
      (Tuples.sepTuple_le C M H w k indices op _)m i j xs hm hi hfit). }
  assert(hdec:dec(UnionRecursion.tagged C M m i(IndexedConstructors.injection C M w j xs))(m,(j,xs))).
  { split;[exact hm|exists i;split;[exact hi|split;[exact hcarrier|reflexivity]]]. }
  apply hs.
  - exact(ConstructorDecoding.dec_mem C M H cval env phi w k u indices frame fields results closed mono maps _ _ hdec).
  - exists(m,(j,xs));split;[exact hdec|].
    intros v hv;apply(P.mem_sep M H)in hv as[hv hc];exact(calls_from_fit P0 m i j xs hm hi hfit v hv hc).
Qed.
Definition kit:GraphRecursion.GraphRecKit C M H outLevel majors(nat*(nat*list V)).
Proof.
  refine {|GraphRecursion.Dec:=dec;GraphRecursion.Pred:=pred;GraphRecursion.Bound:=bound;GraphRecursion.Step:=step;
    GraphRecursion.hpred:=pred_subset;GraphRecursion.hbound:=bound_typed;GraphRecursion.hstep:=graph_step_typed;
    GraphRecursion.hunique:=decoding_unique;GraphRecursion.induction:=decoding_induction|}.
Defined.
Definition recursor z:=GraphRecursion.recAt C M H kit z.
Theorem recursor_mem:forall m i x,m<k->i ∈ indices m->x ∈ P.app C M(carrier m)i->
  recursor(UnionRecursion.tagged C M m i x) ∈ motive m i x.
Proof.
  intros m i x hm hi hx;rewrite <-bound_tagged;apply(GraphRecursion.rec_mem_B C M H kit);apply(UnionRecursion.tagged_mem C M H);assumption.
Qed.
Theorem recursor_eq:forall z e,dec z e->recursor z=step e(P.graph C recursor(pred e)).
Proof.
  intros z e he;apply(GraphRecursion.rec_eq C M H kit);[exact(ConstructorDecoding.dec_mem C M H cval env phi w k u indices frame fields results closed mono maps z e he)|exact he].
Qed.
End Recursor.
End IndexedGraphRecursion.
Print Assumptions IndexedGraphRecursion.recursor_eq.
