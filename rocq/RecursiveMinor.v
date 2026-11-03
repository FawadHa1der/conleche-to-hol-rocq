(** Typed minor applications give the recursor graph's step law. The
    recursive hypotheses are the actual curried functions constructed in
    RecursiveHypothesis; no semantic step or induction kit is supplied. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc FieldInvariants CtorReturn
  FlatBlockAccess IndexedCtor ConstructorDecoding FlatFieldTelescope TelescopeRecursiveCalls RecursiveHypothesis UnionRec.
Import ListNotations.
Unset Implicit Arguments.
Module RecursiveMinor.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Record Slot:=mkSlot{slotIndex:nat;slotKind:NestFieldKind;slotTarget:nat;slotNormal:Expr;slotDomains:list Expr;slotLeaf:Expr}.
Definition SlotOk ctx ids d s:=
  nth_error(FlatBlockAccessibility.datumKinds d)(slotIndex s)=Some(slotKind s) /\
  FlatFieldTelescope.Targets(slotKind s)(slotTarget s) /\
  nth_error(FlatBlockAccessibility.datumNormals d)(slotIndex s)=Some(slotNormal s) /\
  TelescopeRecursiveCalls.LeafPath ctx ids(hiAt ctx 0+slotIndex s)(slotNormal s)(slotDomains s)(slotLeaf s)(slotTarget s).
Section Minor.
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
Local Abbreviation majors:=(UnionRecursion.unionSet C M k indices carrier).
Local Abbreviation pred:=(RecursiveHypothesis.pred C M H cval env phi ctx w u ids params data).
Variables(slots:nat->nat->list Slot)(bound:V->V)(minors:nat->nat->V).
Definition slotValue xs g s:=RecursiveHypothesis.value C M H cval env phi ctx w u ids params data
  (slotIndex s)(slotDomains s)(slotLeaf s)(slotTarget s)xs(nth(slotIndex s)xs(P.pt C M))g.
Definition slotType xs s:=RecursiveHypothesis.type C M H cval env phi ctx w u ids params data
  (slotIndex s)(slotDomains s)(slotLeaf s)(slotTarget s)xs(nth(slotIndex s)xs(P.pt C M))bound.
Definition hypotheses m j xs g:=map(slotValue xs g)(slots m j).
Fixpoint arrowTypes(tys:list V)(last:V):V:=match tys with []=>last|t::tys=>piV t(fun _=>arrowTypes tys last)end.
Definition node m j xs:=UnionRecursion.tagged C M m
  (IndexedConstructors.indexValue C M H cval env phi(u m)(HoleMonotonicity.consList xs(frame carrier))(nth j(results m)[]))
  (IndexedConstructors.injection C M w j xs).
Definition minorType m j d:=RecursiveHypothesis.piArgs C M H cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)
  (fun xs=>arrowTypes(map(slotType xs)(slots m j))(bound(node m j xs))).
Definition step(e:nat*(nat*list V))g:=SpineModel.apps(minors(fst e)(fst(snd e)))
  (snd(snd e)++hypotheses(fst e)(fst(snd e))(snd(snd e))g).
Hypothesis whnf_reading:WhnfTypeReading cval env phi ops.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis graded:forall m,m<k->forall d,In d(data m)->GradedOn cval env phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Hypothesis slots_checked:forall m j d,m<k->nth_error(data m)j=Some d->Forall(SlotOk ctx ids d)(slots m j).
Hypothesis bound_typed:forall z,z ∈ majors->IsTy(bound z).
Hypothesis minors_typed:forall m j d,m<k->nth_error(data m)j=Some d->minors m j ∈ minorType m j d.
Theorem slot_typed:forall m j d xs,m<k->nth_error(data m)j=Some d->
  HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  forall s,SlotOk ctx ids d s->forall g,g ∈ P.piSet C M(pred(m,(j,xs)))bound->slotValue xs g s ∈ slotType xs s.
Proof.
  intros m j d xs hm hd hfit s[hk[hkind[hn hp]]]g hg.
  assert(hxs:nth_error xs(slotIndex s)=Some(nth(slotIndex s)xs(P.pt C M))).
  { apply nth_error_nth';pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hfit)as hl.
    unfold FlatBlockAccessibility.normalFields in hl;rewrite ConstructorFieldInvariants.readFields_length in hl.
    assert(slotIndex s<length(FlatBlockAccessibility.datumNormals d))by(apply nth_error_Some;rewrite hn;discriminate);lia. }
  exact(RecursiveHypothesis.value_mem C M H cval env phi ops ctx w u ids params data whnf_reading checked scoped graded former_arity
    m j d xs(slotIndex s)(slotKind s)(slotTarget s)(slotNormal s)(slotDomains s)(slotLeaf s)(nth(slotIndex s)xs(P.pt C M))
    hm hd hfit hk hkind hn hp hxs bound bound_typed g hg).
Qed.
Lemma arrowTypes_apply:forall tys vs last f,Forall2(P.mem C)vs tys->f ∈ arrowTypes tys last->SpineModel.apps f vs ∈ last.
Proof.
  intros tys vs last f hm;revert f;induction hm;intros f hf;[exact hf|].
  cbn[SpineModel.apps];apply IHhm;exact(@app_mem_piV V ST y f x(fun _=>arrowTypes l' last)hf H0).
Qed.
Theorem step_typed:forall z e,
  ConstructorDecoding.Dec C M H cval env phi w k u indices frame fields results z e->
  forall g,g ∈ P.piSet C M(pred e)bound->step e g ∈ bound z.
Proof.
  intros z[m[j xs]][hm[i[hi[[hj[hfit hidx]]hz]]]]g hg.
  cbn[fst snd]in hm,hi,hj,hfit,hidx,hz,hg.
  assert(hjdata:j<length(data m))by(unfold FlatBlockAccessibility.fields in hj;rewrite length_map in hj;exact hj).
  set(d:=nth j(data m)FlatBlockAccessibility.defaultDatum).
  assert(hd:nth_error(data m)j=Some d)by(apply nth_error_nth';exact hjdata).
  assert(hfields:nth_error(fields m)j=Some(FlatBlockAccessibility.normalFields ctx d)).
  { unfold FlatBlockAccessibility.fields;rewrite nth_error_map,hd;reflexivity. }
  rewrite(nth_error_nth _ _ [] hfields)in hfit.
  assert(hnode:z=node m j xs)by(unfold node;rewrite hidx;exact hz);rewrite hnode.
  unfold step;cbn[fst snd];rewrite SpineModel.apps_append.
  apply(arrowTypes_apply(map(slotType xs)(slots m j))(hypotheses m j xs g)(bound(node m j xs))(SpineModel.apps(minors m j)xs)).
  - unfold hypotheses;pose proof(slots_checked m j d hm hd)as hs;induction hs;cbn[map];constructor;[exact(slot_typed m j d xs hm hd hfit x H0 g hg)|exact IHhs].
  - exact(RecursiveHypothesis.piArgs_app C M H cval env phi(FlatBlockAccessibility.normalFields ctx d)(frame carrier)
      (fun xs=>arrowTypes(map(slotType xs)(slots m j))(bound(node m j xs)))(minors m j)(minors_typed m j d hm hd)xs hfit).
Qed.
End Minor.
End RecursiveMinor.
Print Assumptions RecursiveMinor.step_typed.
