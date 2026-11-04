(** The induction hypotheses passed to a generated minor are constructed
    functions, not supplied values. Every fitting application is in the
    actual guarded predecessor set; graph membership therefore gives the
    motive membership of the entire curried hypothesis. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc FlatBlockAccess
  IndexedCtor ConstructorDecoding FlatFieldTelescope TelescopeRecursiveCalls UnionRec.
From ConLeche Require Import RecursiveHypothesis SourceTelescopeCalls SourceClaims SourceFramedReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRecursiveHypothesis.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Import RecursiveHypothesis.
Section Hypotheses.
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
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results).
Local Abbreviation majors:=(UnionRecursion.unionSet C M k indices carrier).
Local Abbreviation calls:=(TelescopeRecursiveCalls.Calls C M H cval env phi ctx w u ids params data).
Definition pred e:=P.sep C M majors(calls e).
Definition target l ds leaf t xs v ys:=UnionRecursion.tagged C M t
  (TelescopeRecursiveCalls.indexAt C M H cval env phi ctx u ids params carrier l ds leaf t xs ys)(SpineModel.apps v ys).
Definition value l ds leaf t xs v g:=MemberHoleFrames.holeFam C M H cval env phi
  (HoleMonotonicity.consList(firstn l xs)(frame carrier))(FlatTelescopeAccessibility.readFields(hiAt ctx 0+l)ds)
  (fun ys=>P.app C M g(target l ds leaf t xs v ys)).
Definition type l ds leaf t xs v(bound:V->V):=piArgs C M H cval env phi
  (HoleMonotonicity.consList(firstn l xs)(frame carrier))(FlatTelescopeAccessibility.readFields(hiAt ctx 0+l)ds)
  (fun ys=>bound(target l ds leaf t xs v ys)).
Hypothesis normal:forall dep e nf,opWhnf ops env dep e=ret nf->SourceClaims.Red env model phi dep e nf.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis annotated:forall m,m<k->forall d,In d(data m)->SourceFramedReading.On env model phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Theorem target_mem:forall m j d xs l kind t nf ds leaf v,m<k->nth_error(data m)j=Some d->
  HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  nth_error(FlatBlockAccessibility.datumKinds d)l=Some kind->FlatFieldTelescope.Targets kind t->
  nth_error(FlatBlockAccessibility.datumNormals d)l=Some nf->
  TelescopeRecursiveCalls.LeafPath ctx ids(hiAt ctx 0+l)nf ds leaf t->nth_error xs l=Some v->
  forall ys,HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(firstn l xs)(frame carrier))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0+l)ds)ys->
  target l ds leaf t xs v ys ∈ pred(m,(j,xs)).
Proof.
  intros m j d xs l kind t nf ds leaf v hm hd hfit hk hkind hn hp hv ys hys.
  destruct(SourceTelescopeCalls.field_target C M H env model phi ops ctx w u ids params data
    normal checked annotated former_arity m d carrier xs l kind t nf ds leaf v ys hm
    (nth_error_In _ _ hd)(Tuples.lfpTuple_mem C M H w k indices _)hfit hk hkind hn hp hv hys)as[ht[hi hx]].
  unfold pred;apply(P.mem_sep M H);split.
  - apply(UnionRecursion.tagged_mem C M H);assumption.
  - exists d,l,nf,kind,t,ds,leaf,v,ys;split;[exact hd|split;[exact hk|split;[exact hkind|split;[exact hn|]]]].
    split;[exact hp|split;[exact hv|split;[exact hys|reflexivity]]].
Qed.
Theorem value_mem:forall m j d xs l kind t nf ds leaf v,m<k->nth_error(data m)j=Some d->
  HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  nth_error(FlatBlockAccessibility.datumKinds d)l=Some kind->FlatFieldTelescope.Targets kind t->
  nth_error(FlatBlockAccessibility.datumNormals d)l=Some nf->
  TelescopeRecursiveCalls.LeafPath ctx ids(hiAt ctx 0+l)nf ds leaf t->nth_error xs l=Some v->
  forall bound,(forall z,z ∈ majors->IsTy(bound z))->forall g,g ∈ P.piSet C M(pred(m,(j,xs)))bound->
  value l ds leaf t xs v g ∈ type l ds leaf t xs v bound.
Proof.
  intros m j d xs l kind t nf ds leaf v hm hd hf hk hkind hn hp hv bound hb g hg.
  unfold value,type;apply holeFam_mem_piArgs.
  - intros ys hys;apply(P.app_mem_piSet M H _ _ g _ hg).
    exact(target_mem m j d xs l kind t nf ds leaf v hm hd hf hk hkind hn hp hv ys hys).
  - intros ys hys;apply hb;pose proof(target_mem m j d xs l kind t nf ds leaf v hm hd hf hk hkind hn hp hv ys hys)as ht.
    apply(P.mem_sep M H)in ht;exact(proj1 ht).
Qed.
Theorem value_app:forall l ds leaf t xs v g ys,
  HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(firstn l xs)(frame carrier))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0+l)ds)ys->
  SpineModel.apps(value l ds leaf t xs v g)ys=P.app C M g(target l ds leaf t xs v ys).
Proof.
  intros l ds leaf t xs v g ys hy;unfold value.
  exact(MemberHoleFrames.holeFam_app C M H cval env phi(FlatTelescopeAccessibility.readFields(hiAt ctx 0+l)ds)
    (HoleMonotonicity.consList(firstn l xs)(frame carrier))ys(fun zs=>P.app C M g(target l ds leaf t xs v zs))hy).
Qed.
Theorem graph_value_app:forall m j d xs l kind t nf ds leaf v,m<k->nth_error(data m)j=Some d->
  HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  nth_error(FlatBlockAccessibility.datumKinds d)l=Some kind->FlatFieldTelescope.Targets kind t->
  nth_error(FlatBlockAccessibility.datumNormals d)l=Some nf->
  TelescopeRecursiveCalls.LeafPath ctx ids(hiAt ctx 0+l)nf ds leaf t->nth_error xs l=Some v->
  forall rec ys,HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(firstn l xs)(frame carrier))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0+l)ds)ys->
  SpineModel.apps(value l ds leaf t xs v(P.graph C rec(pred(m,(j,xs)))))ys=rec(target l ds leaf t xs v ys).
Proof.
  intros m j d xs l kind t nf ds leaf v hm hd hf hk hkind hn hp hv rec ys hys;rewrite value_app by exact hys.
  apply(P.app_graph M H);exact(target_mem m j d xs l kind t nf ds leaf v hm hd hf hk hkind hn hp hv ys hys).
Qed.
End Hypotheses.
End SourceRecursiveHypothesis.
Print Assumptions SourceRecursiveHypothesis.value_mem.
Print Assumptions SourceRecursiveHypothesis.graph_value_app.
