(** Canonical functions denoted by generated recursive hypotheses. Exact
    retained index fitting connects their motive applications to the tagged
    graph bound and their recursive calls to the graph predecessor values.
    Equality uses lamV/piV congruence only on fitting arguments. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc FlatBlockAccess FieldInvariants CtorReturn
  IndexedCtor FlatFieldTelescope TelescopeRecursiveCalls RecursiveHypothesis RecursiveMinor FlatRecursor
  TupleTower CurriedIndexRecursor RecursiveIndexFit.
Import ListNotations.
Unset Implicit Arguments.
Module RecursiveSlotModel.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Congruence.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma functions_congr:forall fs rho f g,
  (forall xs,HoleMonotonicity.SpineFit cval env phi rho fs xs->f xs=g xs)->
  MemberHoleFrames.holeFam C M H cval env phi rho fs f=MemberHoleFrames.holeFam C M H cval env phi rho fs g.
Proof.
  induction fs;intros rho f g he;[exact(he[]I)|cbn[MemberHoleFrames.holeFam];apply lamV_congr;intros x hx;apply IHfs].
  intros xs hxs;apply(he(x::xs));split;assumption.
Qed.
Lemma types_congr:forall fs rho f g,
  (forall xs,HoleMonotonicity.SpineFit cval env phi rho fs xs->f xs=g xs)->
  RecursiveHypothesis.piArgs C M H cval env phi rho fs f=RecursiveHypothesis.piArgs C M H cval env phi rho fs g.
Proof.
  induction fs;intros rho f g he;[exact(he[]I)|cbn[RecursiveHypothesis.piArgs];apply piV_congr;intros x hx;apply IHfs].
  intros xs hxs;apply(he(x::xs));split;assumption.
Qed.
End Congruence.
Section Slots.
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
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results).
Definition source xs s:=HoleMonotonicity.consList(firstn(RecursiveMinor.slotIndex s)xs)(frame carrier).
Definition args xs s ys:=RecursiveIndexFit.args C M H cval env phi ctx u ids params carrier
  (RecursiveMinor.slotIndex s)(RecursiveMinor.slotDomains s)(RecursiveMinor.slotLeaf s)xs ys.
Definition field xs s:=nth(RecursiveMinor.slotIndex s)xs(P.pt C M).
Hypothesis whnf_reading:WhnfTypeReading cval env phi ops.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis graded:forall m,m<k->forall d,In d(data m)->GradedOn cval env phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Lemma slot_nth:forall d xs,HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  forall s,RecursiveMinor.SlotOk ctx ids d s->nth_error xs(RecursiveMinor.slotIndex s)=Some(field xs s).
Proof.
  intros d xs hf s[hk[hkind[hn hp]]];apply nth_error_nth'.
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hf)as hl.
  unfold FlatBlockAccessibility.normalFields in hl;rewrite ConstructorFieldInvariants.readFields_length in hl.
  assert(RecursiveMinor.slotIndex s<length(FlatBlockAccessibility.datumNormals d))by(apply nth_error_Some;rewrite hn;discriminate);lia.
Qed.
Theorem motive_function:forall m j d xs,m<k->nth_error(data m)j=Some d->
  HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  forall s,RecursiveMinor.SlotOk ctx ids d s->forall motives,
  (u(RecursiveMinor.slotTarget s)=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval env phi params(ids(RecursiveMinor.slotTarget s))))->
  RecursiveHypothesis.piArgs C M H cval env phi(source xs s)
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0+RecursiveMinor.slotIndex s)(RecursiveMinor.slotDomains s))
    (fun ys=>SpineModel.apps(motives(RecursiveMinor.slotTarget s))(args xs s ys++[SpineModel.apps(field xs s)ys]))=
  RecursiveMinor.slotType C M H cval env phi ctx w u ids params data(FlatRecursor.bound C M H ids motives)xs s.
Proof.
  intros m j d xs hm hd hf s hs motives hprop;pose proof(slot_nth d xs hf s hs)as hv.
  destruct hs as[hk[hkind[hn hp]]].
  unfold RecursiveMinor.slotType,RecursiveHypothesis.type;apply types_congr;intros ys hys.
  unfold RecursiveHypothesis.target;rewrite FlatRecursor.bound_tagged;unfold FlatRecursor.motive.
  rewrite(RecursiveIndexFit.field_projection C M H cval env phi ops ctx w u ids params data
    whnf_reading checked scoped graded former_arity m d carrier xs(RecursiveMinor.slotIndex s)(RecursiveMinor.slotKind s)
    (RecursiveMinor.slotTarget s)(RecursiveMinor.slotNormal s)(RecursiveMinor.slotDomains s)(RecursiveMinor.slotLeaf s)(field xs s)ys
    hm(nth_error_In _ _ hd)(Tuples.lfpTuple_mem C M H w k indices _)hf hk hkind hn hp hv hys hprop);reflexivity.
Qed.
Theorem recursive_function:forall m j d xs,m<k->nth_error(data m)j=Some d->
  HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  forall s,RecursiveMinor.SlotOk ctx ids d s->forall rec,
  MemberHoleFrames.holeFam C M H cval env phi(source xs s)
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0+RecursiveMinor.slotIndex s)(RecursiveMinor.slotDomains s))
    (fun ys=>SpineModel.apps(CurriedIndexRecursor.value C M H cval env phi u ids params carrier rec(RecursiveMinor.slotTarget s))
      (args xs s ys++[SpineModel.apps(field xs s)ys]))=
  RecursiveMinor.slotValue C M H cval env phi ctx w u ids params data xs
    (P.graph C rec(RecursiveHypothesis.pred C M H cval env phi ctx w u ids params data(m,(j,xs))))s.
Proof.
  intros m j d xs hm hd hf s hs rec;pose proof(slot_nth d xs hf s hs)as hv.
  destruct hs as[hk[hkind[hn hp]]].
  unfold RecursiveMinor.slotValue,RecursiveHypothesis.value;apply functions_congr;intros ys hys.
  pose proof(RecursiveIndexFit.field_indices_fit C M H cval env phi ops ctx w u ids params data
    whnf_reading checked scoped graded former_arity m d carrier xs(RecursiveMinor.slotIndex s)(RecursiveMinor.slotKind s)
    (RecursiveMinor.slotTarget s)(RecursiveMinor.slotNormal s)(RecursiveMinor.slotDomains s)(RecursiveMinor.slotLeaf s)(field xs s)ys
    hm(nth_error_In _ _ hd)(Tuples.lfpTuple_mem C M H w k indices _)hf hk hkind hn hp hv hys)as hi.
  destruct(TelescopeRecursiveCalls.field_target C M H cval env phi ops ctx w u ids params data
    whnf_reading checked scoped graded former_arity m d carrier xs(RecursiveMinor.slotIndex s)(RecursiveMinor.slotKind s)
    (RecursiveMinor.slotTarget s)(RecursiveMinor.slotNormal s)(RecursiveMinor.slotDomains s)(RecursiveMinor.slotLeaf s)(field xs s)ys
    hm(nth_error_In _ _ hd)(Tuples.lfpTuple_mem C M H w k indices _)hf hk hkind hn hp hv hys)as[ht[htidx hmem]].
  rewrite RecursiveIndexFit.indexAt_args in hmem.
  unfold args;etransitivity;[exact(CurriedIndexRecursor.value_app C M H cval env phi u ids params carrier rec _ _ _ hi hmem)|].
  rewrite(P.app_graph M H).
  - unfold RecursiveHypothesis.target;rewrite RecursiveIndexFit.indexAt_args;reflexivity.
  - exact(RecursiveHypothesis.target_mem C M H cval env phi ops ctx w u ids params data whnf_reading checked scoped graded former_arity
      m j d xs(RecursiveMinor.slotIndex s)(RecursiveMinor.slotKind s)(RecursiveMinor.slotTarget s)(RecursiveMinor.slotNormal s)
      (RecursiveMinor.slotDomains s)(RecursiveMinor.slotLeaf s)(field xs s)hm hd hf hk hkind hn hp hv ys hys).
Qed.
End Slots.
End RecursiveSlotModel.
Print Assumptions RecursiveSlotModel.motive_function.
Print Assumptions RecursiveSlotModel.recursive_function.
