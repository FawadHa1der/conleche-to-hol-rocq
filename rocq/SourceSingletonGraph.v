(** Contextual source construction of the graph recursor for checked flat indexed/mutual blocks.
    LFP closure, monotonicity, decoding, guarded-call induction, and step
    typing are all derived here from the accepted field data. The remaining
    source prefix premises are the typings of its motives and minors and
    its computed recursive-slot syntax. Indexed singleton decoding extends
    the same graph to Prop-to-Type elimination; its conditions are explicit.

    Classical accessibility uses exactly the explicit OccChoice, TupleExt
    and TreeMeta parameters already exposed by FlatBlockAccess. They are
    not new fields in primitive Ops/Laws or in Meta V. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access GraphRec TaggedSum TupleTower
  Syntax Denotes Semantics SpineModel BlockInstall BlockPositivity OpenTyping FlatPosMono
  HoleMono HoleAcc HoleFrame HoleFitAcc FlatTeleAcc FlatBlockAccess IndexedCtor IndexedCtorAccess
  ConstructorDecoding IndexedFitMono FlatFieldTelescope TelescopeRecursiveCalls RecursiveHypothesis RecursiveMinor UnionRec
  SourceClaims SourceFramedReading SourceFlatBlockAccessibility SourceRecursiveMinor SourceTelescopeCalls IndexedSingletonDecode.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSingletonGraph.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Recursor.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list FlatBlockAccessibility.CtorDatum).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval env phi w k u ids params).
Local Abbreviation fields:=(FlatBlockAccessibility.fields ctx data).
Local Abbreviation results:=(FlatBlockAccessibility.results ctx data).
Local Abbreviation op:=(IndexedConstructors.operator C M H cval env phi w u indices frame fields results).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results).
Local Abbreviation majors:=(UnionRecursion.unionSet C M k indices carrier).
Local Abbreviation dec:=(ConstructorDecoding.Dec C M H cval env phi w k u indices frame fields results).
Local Abbreviation restricted:=(ConstructorDecoding.restricted C M H cval env phi w k u indices frame fields results).
Local Abbreviation pred:=(RecursiveHypothesis.pred C M H cval env phi ctx w u ids params data).
Local Abbreviation accessBound:=(HoleFitAccessibility.blockBound C M H cval env phi w k u ids params fields
  (FlatBlockAccessibility.ord data)(FlatBlockAccessibility.af C M H cval env phi ctx w data)).
Variables(outLevel:nat)(motives:nat->V)(minors:nat->nat->V)(slots:nat->nat->list RecursiveMinor.Slot).
Definition motive m i x:=SpineModel.apps(motives m)(TupleTowers.projList C M(length(ids m))i++[x]).
Definition bound z:=TaggedSums.natFibre C M
  (fun m=>motive m(P.sfst C M(P.ssnd C M z))(P.ssnd C M(P.ssnd C M z)))(P.sfst C M z).
Local Abbreviation step:=(RecursiveMinor.step C M H cval env phi ctx w u ids params data slots minors).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis annotated:forall m,m<k->forall d,In d(data m)->SourceFramedReading.On env model phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis sized:forall m,m<k->forall d,In d(data m)->FlatTelescopeAccessibility.FieldsBoundOn C M H cval env phi w rel
  (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Hypothesis slots_checked:forall m j d,m<k->nth_error(data m)j=Some d->Forall(RecursiveMinor.SlotOk ctx ids d)(slots m j).
Hypothesis motives_typed:forall m i x,m<k->i ∈ indices m->x ∈ P.app C M(carrier m)i->motive m i x ∈ typeU outLevel.
Hypothesis minors_typed:forall m j d,m<k->nth_error(data m)j=Some d->
  minors m j ∈ RecursiveMinor.minorType C M H cval env phi ctx w u ids params data slots bound m j d.
Hypothesis regime:outLevel=0 \/ w<>0 \/
  IndexedSingletonDecode.Conditions C M H cval env phi w k u indices frame fields results
    (fun m=>length(ids m))(fun m=>TupleTowers.teleOfFields C M H cval env phi params(ids m)).
Lemma accessible:IndexedConstructorAccess.FitAcc C M H cval env phi w k u indices frame fields results accessBound.
Proof.
  exact(SourceFlatBlockAccessibility.accepted_fields_fitAcc C M H env model phi ops ctx w u ids params data
    normal checked annotated sized former_arity OccChoice).
Qed.
Lemma closed:exists x,Tuples.IsClosedTuple C M w k indices op x.
Proof.
  exact(SourceFlatBlockAccessibility.accepted_operator_closed C M H env model phi ops ctx w u ids params data
    normal checked annotated sized former_arity OccChoice TupleExt TreeMeta).
Qed.
Lemma mono:Tuples.MonoTuple C M w k indices op.
Proof. exact(IndexedConstructorAccess.fitAcc_mono C M H cval env phi w k u indices frame fields results accessBound accessible). Qed.
Lemma maps:Tuples.MapsTuple C M w k indices op.
Proof.
  apply(IndexedConstructors.operator_maps C M H cval env phi w k u indices frame fields results).
  exact(SourceFlatBlockAccessibility.accepted_fields_bound C M H env model phi ops ctx w u ids params data normal checked annotated sized).
Qed.
Lemma bound_tagged:forall m i x,bound(UnionRecursion.tagged C M m i x)=motive m i x.
Proof.
  intros;unfold bound,UnionRecursion.tagged;rewrite !(P.sfst_kpair M H),!(P.ssnd_kpair M H),!(P.sfst_kpair M H).
  apply(TaggedSums.natFibre_vnat C M H).
Qed.
Lemma bound_typed:forall z,z ∈ majors->bound z ∈ typeU outLevel.
Proof.
  intros z hz;apply(UnionRecursion.mem_unionSet C M H)in hz as[m[hm[i[hi[x[hx ->]]]]]];rewrite bound_tagged;exact(motives_typed m i x hm hi hx).
Qed.
Lemma pred_subset:forall z,z ∈ majors->forall e,dec z e->Families.Subset C(pred e)majors.
Proof. intros z hz e he v hv;apply(P.mem_sep M H)in hv;exact(proj1 hv). Qed.
Lemma step_typed:forall z e,dec z e->forall g,g ∈ P.piSet C M(pred e)bound->step e g ∈ bound z.
Proof.
  apply(SourceRecursiveMinor.step_typed C M H env model phi ops ctx w u ids params data slots bound minors
    normal checked annotated former_arity slots_checked).
  - intros z hz;apply(@IsTy_of_mem_typeU V ST outLevel);exact(bound_typed z hz).
  - exact minors_typed.
Qed.
Lemma graph_step:forall z,z ∈ majors->forall e,dec z e->forall g,
  g ∈ P.piSet C M(pred e)(fun v=>P.app C M(GraphRecursion.gGraph C M outLevel majors dec pred bound step)v)->
  step e g ∈ bound z.
Proof.
  intros z hz e he g hg;apply(step_typed z e he g).
  eapply(GraphRecursion.piSet_mono C M H);[|exact hg].
  intros v hv y hy;exact(GraphRecursion.gGraph_mem_B C M H outLevel majors dec pred bound step bound_typed pred_subset
    v y(pred_subset z hz e he v hv)hy).
Qed.
Lemma unique:forall z,z ∈ majors->forall e e',dec z e->dec z e'->e=e' \/ forall y y',y ∈ bound z->y' ∈ bound z->y=y'.
Proof.
  intros z hz e e' he he';destruct regime as[hl|[hw|hsingle]].
  - apply(GraphRecursion.huniq_of_prop C M H majors dec bound);[intros v hv;rewrite <-hl;apply bound_typed;exact hv|exact hz|exact he|exact he'].
  - left;exact(ConstructorDecoding.unique_positive C M H cval env phi w k u indices frame fields results closed mono maps z e e' hw he he').
  - left;exact(IndexedSingletonDecode.unique C M H cval env phi w k u indices frame fields results
      (fun m=>length(ids m))(fun m=>TupleTowers.teleOfFields C M H cval env phi params(ids m))hsingle z e e' he he').
Qed.
Lemma call_induction:forall q:V->Prop,
  (forall z,z ∈ majors->(exists e,dec z e /\ forall v,v ∈ pred e->q v)->q z)->forall z,z ∈ majors->q z.
Proof.
  intros q hs;apply(ConstructorDecoding.induction C M H cval env phi w k u indices frame fields results closed mono maps q).
  intros m i j xs hm hi hfit.
  assert(hcarrier:ConstructorDecoding.Fit C M H cval env phi u frame fields results carrier m i j xs).
  { exact(IndexedFitMonotonicity.fit_mono C M H cval env phi w k u indices frame fields results accessBound accessible
      (restricted q)carrier(Tuples.sepTuple_mem C M H w k indices op _)(Tuples.lfpTuple_mem C M H w k indices op)
      (Tuples.sepTuple_le C M H w k indices op _)m i j xs hm hi hfit). }
  assert(hdec:dec(UnionRecursion.tagged C M m i(IndexedConstructors.injection C M w j xs))(m,(j,xs))).
  { split;[exact hm|exists i;split;[exact hi|split;[exact hcarrier|reflexivity]]]. }
  apply hs;[exact(ConstructorDecoding.dec_mem C M H cval env phi w k u indices frame fields results closed mono maps _ _ hdec)|].
  exists(m,(j,xs));split;[exact hdec|].
  intros v hv;apply(P.mem_sep M H)in hv as[hv hc].
  exact(SourceTelescopeCalls.calls_from_fit C M H env model phi ops ctx w u ids params data
    normal checked annotated former_arity q m i j xs hm hi hfit v hc).
Qed.
Definition kit:GraphRecursion.GraphRecKit C M H outLevel majors(nat*(nat*list V)).
Proof.
  refine{|GraphRecursion.Dec:=dec;GraphRecursion.Pred:=pred;GraphRecursion.Bound:=bound;GraphRecursion.Step:=step;
    GraphRecursion.hpred:=pred_subset;GraphRecursion.hbound:=bound_typed;GraphRecursion.hstep:=graph_step;
    GraphRecursion.hunique:=unique;GraphRecursion.induction:=call_induction|}.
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
End SourceSingletonGraph.
Print Assumptions SourceSingletonGraph.recursor_mem.
Print Assumptions SourceSingletonGraph.recursor_eq.
