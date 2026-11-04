(** The original frozen stored recursor value satisfies membership and
    its graph equation in the full indexed singleton regime. All original
    value definitions are retained; only the proved decoder condition is
    added to the earlier positive-payload/Prop-output cases. The same
    explicit accessibility metatheory remains required. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access GraphRec TupleTower
  Syntax Denotes Semantics SpineModel BlockInstall BlockPositivity OpenTyping FlatPosMono
  HoleMono HoleAcc HoleFrame FlatTeleAcc FlatBlockAccess IndexedCtor ConstructorDecoding
  RecursiveHypothesis RecursiveMinor UnionRec FlatRecursor CurriedIndexRecursor FlatRecursorValue IndexedSingletonDecode IndexedSingletonRecursorValue FrozenBlockRecursor.
Import ListNotations.
Unset Implicit Arguments.
Module SingletonFrozenRecursor.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Full.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval cval':Name->(Name->nat)->V)(env env':Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)
  (base:nat->V)(prefix:list Expr)(outLevel:nat)(motivePos:nat->nat)(minorPos:nat->nat->nat)
  (slots:nat->nat->list RecursiveMinor.Slot).
Let k:=(length(ctxNames ctx)).
Let params values:=(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base).
Let motives values m:=(nth(motivePos m)values(P.pt C M)).
Let minors values m j:=(nth(minorPos m j)values(P.pt C M)).
Let carrier values:=(IndexedConstructors.carrier C M H cval env phi w k u
  (MemberHoleFrames.indices C M H cval env phi u ids(params values))
  (MemberHoleFrames.frame C M H cval env phi k u ids(params values))
  (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)).
Let recursor values:=(FlatRecursorValue.recursor C M H cval env phi ctx w u ids(params values)data
  outLevel(motives values)(minors values)slots).
Let atPrefix values m:=(FlatRecursorValue.curried C M H cval env phi ctx w u ids(params values)data
  outLevel(motives values)(minors values)slots m).
Let typeAt values m:=(FlatRecursorValue.curriedType C M H cval env phi ctx w u ids(params values)data(motives values)m).
Let value m:=(FrozenBlockRecursor.value C M H cval cval' env env' phi ctx w u ids data base prefix outLevel motivePos minorPos slots m).
Let type m:=(FrozenBlockRecursor.type C M H cval cval' env env' phi ctx w u ids data base prefix motivePos m).
Let fits values:=(HoleMonotonicity.SpineFit cval' env' phi base prefix values).
Let indices values:=(MemberHoleFrames.indices C M H cval env phi u ids(params values)).
Let frame values:=(MemberHoleFrames.frame C M H cval env phi k u ids(params values)).
Let rel values:=(MemberHoleFrames.accRel C M H cval env phi w k u ids(params values)).
Let bound values:=(FlatRecursor.bound C M H ids(motives values)).
Let pred values:=(RecursiveHypothesis.pred C M H cval env phi ctx w u ids(params values)data).
Let step values:=(RecursiveMinor.step C M H cval env phi ctx w u ids(params values)data slots(minors values)).
Let dec values:=(ConstructorDecoding.Dec C M H cval env phi w k u(indices values)(frame values)
  (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)).
Theorem prefix_app:forall m values,fits values->SpineModel.apps(value m)values=atPrefix values m.
Proof. intros m values hv;unfold FrozenBlockRecursor.value;exact(MemberHoleFrames.holeFam_app C M H cval' env' phi prefix base values _ hv). Qed.
Theorem full_app:forall m values xs x,fits values->HoleMonotonicity.SpineFit cval env phi(params values)(ids m)xs->
  x ∈ P.app C M(carrier values m)(TupleTowers.tupW C M(u m)xs)->
  SpineModel.apps(value m)(values++xs++[x])=recursor values(UnionRecursion.tagged C M m(TupleTowers.tupW C M(u m)xs)x).
Proof.
  intros m values xs x hv hx hm;rewrite SpineModel.apps_append,prefix_app by exact hv.
  exact(FlatRecursorValue.curried_app C M H cval env phi ctx w u ids(params values)data outLevel(motives values)(minors values)slots m xs x hx hm).
Qed.
Hypothesis whnf_reading:WhnfTypeReading cval env phi ops.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis graded:forall values,fits values->forall m,m<k->forall d,In d(data m)->
  GradedOn cval env phi(rel values)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis sized:forall values,fits values->forall m,m<k->forall d,In d(data m)->
  FlatTelescopeAccessibility.FieldsBoundOn C M H cval env phi w(rel values)
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Hypothesis slots_checked:forall m j d,m<k->nth_error(data m)j=Some d->Forall(RecursiveMinor.SlotOk ctx ids d)(slots m j).
Hypothesis motives_typed:forall values,fits values->forall m i x,m<k->i ∈ indices values m->x ∈ P.app C M(carrier values m)i->
  FlatRecursor.motive C M H ids(motives values)m i x ∈ typeU outLevel.
Hypothesis minors_typed:forall values,fits values->forall m j d,m<k->nth_error(data m)j=Some d->
  minors values m j ∈ RecursiveMinor.minorType C M H cval env phi ctx w u ids(params values)data slots(bound values)m j d.
Hypothesis regime:forall values,fits values->outLevel=0 \/ w<>0 \/
  IndexedSingletonDecode.Conditions C M H cval env phi w k u(indices values)(frame values)
    (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)
    (fun m=>length(ids m))(fun m=>TupleTowers.teleOfFields C M H cval env phi(params values)(ids m)).
Hypothesis index_props:forall values,fits values->forall m,m<k->u m=0->
  TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval env phi(params values)(ids m)).
Theorem value_mem:forall m,m<k->value m ∈ type m.
Proof.
  intros m hm;apply RecursiveHypothesis.holeFam_mem_piArgs.
  - intros values hv;exact(IndexedSingletonRecursorValue.curried_mem C M H cval env phi ops ctx w u ids(params values)data
      outLevel(motives values)(minors values)slots whnf_reading checked scoped(graded values hv)(sized values hv)former_arity
      OccChoice TupleExt TreeMeta slots_checked(motives_typed values hv)(minors_typed values hv)(regime values hv)(index_props values hv)m hm).
  - intros values hv;unfold FrozenBlockRecursor.typeAt,FlatRecursorValue.curriedType,CurriedIndexRecursor.type;
      apply RecursiveHypothesis.piArgs_isTy;intros;apply IsTy_piV.
Qed.
Theorem full_rule:forall m values xs x e,fits values->HoleMonotonicity.SpineFit cval env phi(params values)(ids m)xs->
  x ∈ P.app C M(carrier values m)(TupleTowers.tupW C M(u m)xs)->
  dec values(UnionRecursion.tagged C M m(TupleTowers.tupW C M(u m)xs)x)e->
  SpineModel.apps(value m)(values++xs++[x])=step values e(P.graph C(recursor values)(pred values e)).
Proof.
  intros m values xs x e hv hx hm he;rewrite(full_app m values xs x hv hx hm).
  exact(IndexedSingletonRecursorValue.recursor_eq C M H cval env phi ops ctx w u ids(params values)data
    outLevel(motives values)(minors values)slots whnf_reading checked scoped(graded values hv)(sized values hv)former_arity
    OccChoice TupleExt TreeMeta slots_checked(motives_typed values hv)(minors_typed values hv)(regime values hv) _ e he).
Qed.
End Full.
End SingletonFrozenRecursor.
Print Assumptions SingletonFrozenRecursor.value_mem.
Print Assumptions SingletonFrozenRecursor.full_rule.
