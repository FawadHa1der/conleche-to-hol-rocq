(** The existing stored graph value supports indexed singleton Prop-to-Type
    elimination. These theorems prove membership and computation of the
    original FlatRecursorValue definitions, rather than choosing a new value.
    Source singleton/field guards and accessibility metatheory remain explicit. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access GraphRec TaggedSum TupleTower
  Syntax Denotes Semantics SpineModel BlockInstall BlockPositivity OpenTyping FlatPosMono
  HoleMono HoleAcc HoleFrame HoleFitAcc FlatTeleAcc FlatBlockAccess IndexedCtor IndexedCtorAccess
  ConstructorDecoding IndexedFitMono FlatFieldTelescope TelescopeRecursiveCalls RecursiveHypothesis RecursiveMinor UnionRec FlatRecursor CurriedIndexRecursor FlatRecursorValue SingletonConstructorDecode SingletonFlatRecursor IndexedSingletonDecode IndexedSingletonFlatRecursor.
Import ListNotations.
Unset Implicit Arguments.
Module IndexedSingletonRecursorValue.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Value.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list FlatBlockAccessibility.CtorDatum).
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
Variables(outLevel:nat)(motives:nat->V)(minors:nat->nat->V)(slots:nat->nat->list RecursiveMinor.Slot).
Local Abbreviation bound:=(FlatRecursor.bound C M H ids motives).
Local Abbreviation step:=(RecursiveMinor.step C M H cval env phi ctx w u ids params data slots minors).
Local Abbreviation recursor:=(FlatRecursorValue.recursor C M H cval env phi ctx w u ids params data outLevel motives minors slots).
Local Abbreviation curried:=(FlatRecursorValue.curried C M H cval env phi ctx w u ids params data outLevel motives minors slots).
Local Abbreviation curriedType:=(FlatRecursorValue.curriedType C M H cval env phi ctx w u ids params data motives).
Hypothesis whnf_reading:WhnfTypeReading cval env phi ops.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis graded:forall m,m<k->forall d,In d(data m)->GradedOn cval env phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis sized:forall m,m<k->forall d,In d(data m)->FlatTelescopeAccessibility.FieldsBoundOn C M H cval env phi w rel
  (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Hypothesis slots_checked:forall m j d,m<k->nth_error(data m)j=Some d->Forall(RecursiveMinor.SlotOk ctx ids d)(slots m j).
Local Abbreviation motive:=(FlatRecursor.motive C M H ids motives).
Hypothesis motives_typed:forall m i x,m<k->i ∈ indices m->x ∈ P.app C M(carrier m)i->motive m i x ∈ typeU outLevel.
Hypothesis minors_typed:forall m j d,m<k->nth_error(data m)j=Some d->
  minors m j ∈ RecursiveMinor.minorType C M H cval env phi ctx w u ids params data slots bound m j d.
Hypothesis regime:outLevel=0 \/ w<>0 \/
  IndexedSingletonDecode.Conditions C M H cval env phi w k u indices frame fields results
    (fun m=>length(ids m))(fun m=>TupleTowers.teleOfFields C M H cval env phi params(ids m)).
Theorem recursor_mem:forall m i x,m<k->i ∈ indices m->x ∈ P.app C M(carrier m)i->
  recursor(UnionRecursion.tagged C M m i x) ∈ motive m i x.
Proof. exact(IndexedSingletonFlatRecursor.recursor_mem C M H cval env phi ops ctx w u ids params data outLevel motives minors slots whnf_reading checked scoped graded sized former_arity OccChoice TupleExt TreeMeta slots_checked motives_typed minors_typed regime). Qed.
Theorem recursor_eq:forall z e,dec z e->recursor z=step e(P.graph C recursor(pred e)).
Proof. exact(IndexedSingletonFlatRecursor.recursor_eq C M H cval env phi ops ctx w u ids params data outLevel motives minors slots whnf_reading checked scoped graded sized former_arity OccChoice TupleExt TreeMeta slots_checked motives_typed minors_typed regime). Qed.
Hypothesis index_props:forall m,m<k->u m=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval env phi params(ids m)).
Theorem curried_mem:forall m,m<k->curried m ∈ curriedType m.
Proof.
  apply(CurriedIndexRecursor.value_mem C M H cval env phi k u ids params carrier motives recursor outLevel index_props motives_typed recursor_mem).
Qed.
Theorem curried_app:forall m xs x,HoleMonotonicity.SpineFit cval env phi params(ids m)xs->
  x ∈ P.app C M(carrier m)(TupleTowers.tupW C M(u m)xs)->
  SpineModel.apps(curried m)(xs++[x])=recursor(UnionRecursion.tagged C M m(TupleTowers.tupW C M(u m)xs)x).
Proof. exact(CurriedIndexRecursor.value_app C M H cval env phi u ids params carrier recursor). Qed.
End Value.
End IndexedSingletonRecursorValue.
Print Assumptions IndexedSingletonRecursorValue.recursor_mem.
Print Assumptions IndexedSingletonRecursorValue.recursor_eq.
Print Assumptions IndexedSingletonRecursorValue.curried_mem.
