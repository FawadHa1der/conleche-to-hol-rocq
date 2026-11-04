(** The contextually checked full recursor freezes its LFP graph in the checked former model,
    while currying its actual generated prefix in the later constructor
    model. This separation is essential: prefix minors mention the newly
    installed constructors. Uniform semantic premises are displayed and
    supplied by the generated motive/minor reading bridges, not axioms.
    Graph accessibility retains explicit OccChoice/TupleExt/TreeMeta. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access GraphRec TupleTower
  Syntax Denotes Semantics SpineModel BlockInstall BlockPositivity OpenTyping FlatPosMono
  HoleMono HoleAcc HoleFrame FlatTeleAcc FlatBlockAccess IndexedCtor ConstructorDecoding
  RecursiveHypothesis RecursiveMinor UnionRec FlatRecursor CurriedIndexRecursor FlatRecursorValue SourceClaims SourceFramedReading SourceFlatRecursorValue.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFrozenRecursor.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Full.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(env:Env)(model:EnvModel env)(cval':Name->(Name->nat)->V)(env':Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)
  (base:nat->V)(prefix:list Expr)(outLevel:nat)(motivePos:nat->nat)(minorPos:nat->nat->nat)
  (slots:nat->nat->list RecursiveMinor.Slot).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation k:=(length(ctxNames ctx)).
Definition params values:=HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base.
Definition motives values m:=nth(motivePos m)values(P.pt C M).
Definition minors values m j:=nth(minorPos m j)values(P.pt C M).
Definition carrier values:=IndexedConstructors.carrier C M H cval env phi w k u
  (MemberHoleFrames.indices C M H cval env phi u ids(params values))
  (MemberHoleFrames.frame C M H cval env phi k u ids(params values))
  (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data).
Definition recursor values:=FlatRecursorValue.recursor C M H cval env phi ctx w u ids(params values)data
  outLevel(motives values)(minors values)slots.
Definition atPrefix values m:=FlatRecursorValue.curried C M H cval env phi ctx w u ids(params values)data
  outLevel(motives values)(minors values)slots m.
Definition typeAt values m:=FlatRecursorValue.curriedType C M H cval env phi ctx w u ids(params values)data(motives values)m.
Definition value m:=MemberHoleFrames.holeFam C M H cval' env' phi base prefix(fun values=>atPrefix values m).
Definition type m:=RecursiveHypothesis.piArgs C M H cval' env' phi base prefix(fun values=>typeAt values m).
Local Abbreviation fits values:=(HoleMonotonicity.SpineFit cval' env' phi base prefix values).
Local Abbreviation indices values:=(MemberHoleFrames.indices C M H cval env phi u ids(params values)).
Local Abbreviation frame values:=(MemberHoleFrames.frame C M H cval env phi k u ids(params values)).
Local Abbreviation rel values:=(MemberHoleFrames.accRel C M H cval env phi w k u ids(params values)).
Local Abbreviation bound values:=(FlatRecursor.bound C M H ids(motives values)).
Local Abbreviation pred values:=(RecursiveHypothesis.pred C M H cval env phi ctx w u ids(params values)data).
Local Abbreviation step values:=(RecursiveMinor.step C M H cval env phi ctx w u ids(params values)data slots(minors values)).
Local Abbreviation dec values:=(ConstructorDecoding.Dec C M H cval env phi w k u(indices values)(frame values)
  (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)).
Theorem prefix_app:forall m values,fits values->SpineModel.apps(value m)values=atPrefix values m.
Proof. intros m values hv;unfold value;exact(MemberHoleFrames.holeFam_app C M H cval' env' phi prefix base values _ hv). Qed.
Theorem full_app:forall m values xs x,fits values->HoleMonotonicity.SpineFit cval env phi(params values)(ids m)xs->
  x ∈ P.app C M(carrier values m)(TupleTowers.tupW C M(u m)xs)->
  SpineModel.apps(value m)(values++xs++[x])=recursor values(UnionRecursion.tagged C M m(TupleTowers.tupW C M(u m)xs)x).
Proof.
  intros m values xs x hv hx hm;rewrite SpineModel.apps_append,prefix_app by exact hv.
  exact(FlatRecursorValue.curried_app C M H cval env phi ctx w u ids(params values)data outLevel(motives values)(minors values)slots m xs x hx hm).
Qed.
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis annotated:forall values,fits values->forall m,m<k->forall d,In d(data m)->
  SourceFramedReading.On env model phi(rel values)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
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
Hypothesis regime:outLevel=0 \/ w<>0.
Hypothesis index_props:forall values,fits values->forall m,m<k->u m=0->
  TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval env phi(params values)(ids m)).
Theorem value_mem:forall m,m<k->value m ∈ type m.
Proof.
  intros m hm;apply RecursiveHypothesis.holeFam_mem_piArgs.
  - intros values hv;exact(SourceFlatRecursorValue.curried_mem C M H env model phi ops ctx w u ids(params values)data
      outLevel(motives values)(minors values)slots normal checked(annotated values hv)(sized values hv)former_arity
      OccChoice TupleExt TreeMeta slots_checked(motives_typed values hv)(minors_typed values hv)regime(index_props values hv)m hm).
  - intros values hv;unfold typeAt,FlatRecursorValue.curriedType,CurriedIndexRecursor.type;
      apply RecursiveHypothesis.piArgs_isTy;intros;apply IsTy_piV.
Qed.
Theorem full_rule:forall m values xs x e,fits values->HoleMonotonicity.SpineFit cval env phi(params values)(ids m)xs->
  x ∈ P.app C M(carrier values m)(TupleTowers.tupW C M(u m)xs)->
  dec values(UnionRecursion.tagged C M m(TupleTowers.tupW C M(u m)xs)x)e->
  SpineModel.apps(value m)(values++xs++[x])=step values e(P.graph C(recursor values)(pred values e)).
Proof.
  intros m values xs x e hv hx hm he;rewrite(full_app m values xs x hv hx hm).
  exact(SourceFlatRecursorValue.recursor_eq C M H env model phi ops ctx w u ids(params values)data
    outLevel(motives values)(minors values)slots normal checked(annotated values hv)(sized values hv)former_arity
    OccChoice TupleExt TreeMeta slots_checked(motives_typed values hv)(minors_typed values hv)regime _ e he).
Qed.
End Full.
End SourceFrozenRecursor.
Print Assumptions SourceFrozenRecursor.value_mem.
Print Assumptions SourceFrozenRecursor.full_rule.
